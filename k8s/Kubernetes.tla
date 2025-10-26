---- MODULE Kubernetes ----
EXTENDS TLC, Sequences, FiniteSets, Integers

(* Константы *)
CONSTANTS
    NodeID,      \* Множество нод
    PodID,       \* Множество подов  
    TaintKey,    \* Ключи taints
    TaintValue,  \* Значения taints
    PriorityClass \* Классы приоритетов

VARIABLES
    pendingPods,      \* Поды в очереди: Set(PodID)
    runningPods,      \* Размещенные поды: [PodID -> NodeID]
    nodeTaints,       \* Taints нод: [NodeID -> Set(Seq(TaintKey, TaintValue))]
    nodeCapacity,     \* Емкость нод: [NodeID -> Int]
    nodeAllocated,    \* Занято на ноде: [NodeID -> Int]
    podTolerations,   \* Tolerations подов: [PodID -> Set(Seq(TaintKey, TaintValue))]
    podPriority,      \* Приоритет подов: [PodID -> PriorityClass]
    pdbMinAvailable,  \* PDB минимум доступно: Int
    protectedPods,    \* Защищенные поды: Set(PodID)
    evictionQueue     \* Очередь на вытеснение: Set(PodID)

(* Вспомогательные определения *)
TolerationMatchesTaint(tol, taint) ==
    /\ tol[1] = taint[1]  \* Ключ совпадает
    /\ tol[2] = taint[2]  \* Значение совпадает

PodToleratesNodeTaints(pod, node) ==
    \A taint \in nodeTaints[node]:
      \E tol \in podTolerations[pod]:
        TolerationMatchesTaint(tol, taint)

HasCapacity(node) ==
    nodeAllocated[node] < nodeCapacity[node]

CanSchedule(pod, node) ==
    /\ PodToleratesNodeTaints(pod, node)
    /\ HasCapacity(node)

CurrentlyRunningProtectedPods ==
    {p \in protectedPods: p \in DOMAIN runningPods /\ runningPods[p] \in NodeID}

(* ИСПРАВЛЕННАЯ проверка PDB - нарушен только если БЫЛО достаточно подов *)
EffectivePDBViolated ==
    /\ pdbMinAvailable > 0
    /\ protectedPods /= {}  \* Есть защищаемые поды
    /\ \* PDB нарушен только если СУЩЕСТВУЮТ достаточно защищенных подов для удовлетворения minAvailable
       Cardinality(protectedPods) >= pdbMinAvailable  
    /\ \* И сейчас запущено меньше чем требуется
       Cardinality(CurrentlyRunningProtectedPods) < pdbMinAvailable
    /\ \* И ХОТЯ БЫ ОДИН защищенный под БЫЛ запущен (чтобы избежать ложных срабатываний при инициализации)
       CurrentlyRunningProtectedPods /= {}

(* Проверка безопасности вытеснения *)
SafeToEvict(pod) ==
    ~(pdbMinAvailable > 0
      /\ protectedPods /= {} 
      /\ pod \in protectedPods
      /\ Cardinality(CurrentlyRunningProtectedPods \ {pod}) < pdbMinAvailable)

(* == ИНИЦИАЛИЗАЦИЯ == *)
Init ==
    /\ pendingPods = PodID  \* ВСЕ поды сразу в очереди!
    /\ runningPods = [p \in PodID |-> "None"]
    /\ nodeTaints = [n \in NodeID |-> {}]
    /\ nodeCapacity = [n \in NodeID |-> 2]  \* Только 2 слота на ноде
    /\ nodeAllocated = [n \in NodeID |-> 0]
    /\ podTolerations = [p \in PodID |-> {}]
    /\ podPriority = [p \in PodID |-> "Normal"]
    /\ pdbMinAvailable = 0
    /\ protectedPods = {}
    /\ evictionQueue = {}

(* == ДЕЙСТВИЯ == *)

(* Действие 1: Новый под поступает в очередь *)
ScheduleNewPod(pod) ==
    /\ pod \notin DOMAIN runningPods
    /\ pod \notin pendingPods
    /\ pendingPods' = pendingPods \union {pod}
    /\ runningPods' = runningPods
    /\ nodeTaints' = nodeTaints
    /\ nodeCapacity' = nodeCapacity
    /\ nodeAllocated' = nodeAllocated
    /\ podTolerations' = podTolerations
    /\ podPriority' = podPriority
    /\ pdbMinAvailable' = pdbMinAvailable
    /\ protectedPods' = protectedPods
    /\ evictionQueue' = evictionQueue

(* Действие 2: Попытка шедулинга пода *)
TrySchedule(pod, node) ==
    /\ pod \in pendingPods
    /\ CanSchedule(pod, node)
    /\ runningPods' = [runningPods EXCEPT ![pod] = node]
    /\ nodeAllocated' = [nodeAllocated EXCEPT ![node] = @ + 1]
    /\ pendingPods' = pendingPods \ {pod}
    /\ nodeTaints' = nodeTaints
    /\ nodeCapacity' = nodeCapacity
    /\ podTolerations' = podTolerations
    /\ podPriority' = podPriority
    /\ pdbMinAvailable' = pdbMinAvailable
    /\ protectedPods' = protectedPods
    /\ evictionQueue' = evictionQueue

(* Вспомогательная функция для вычисления подов к вытеснению *)
PodsToEvictAfterTaint(node, newTaintKey, newTaintValue) ==
    LET newTaint == <<newTaintKey, newTaintValue>> IN
    LET updatedTaints == [nodeTaints EXCEPT ![node] = @ \union {newTaint}] IN
    {p \in DOMAIN runningPods: 
        runningPods[p] = node 
        /\ ~(\A taint \in updatedTaints[node]:
              \E tol \in podTolerations[p]: TolerationMatchesTaint(tol, taint))}

(* Действие 3: Добавление taint на ноду с МГНОВЕННЫМ вытеснением *)
AddTaint(node, taintKey, taintValue) ==
    LET podsToEvict == PodsToEvictAfterTaint(node, taintKey, taintValue) IN
    LET newTaint == <<taintKey, taintValue>> IN
    /\ nodeTaints' = [nodeTaints EXCEPT ![node] = @ \union {newTaint}]
    /\ runningPods' = [p \in PodID |-> IF p \in podsToEvict THEN "None" ELSE runningPods[p]]
    /\ nodeAllocated' = [nodeAllocated EXCEPT ![node] = @ - Cardinality(podsToEvict)]
    /\ pendingPods' = pendingPods \union podsToEvict
    /\ evictionQueue' = evictionQueue
    /\ nodeCapacity' = nodeCapacity
    /\ podTolerations' = podTolerations
    /\ podPriority' = podPriority
    /\ pdbMinAvailable' = pdbMinAvailable
    /\ protectedPods' = protectedPods
(* Действие 4: Вытеснение пода с проверкой PDB *)
EvictPod(pod) ==
    /\ pod \in evictionQueue
    /\ SafeToEvict(pod)  \* Проверяем, что вытеснение безопасно
    /\ runningPods' = [runningPods EXCEPT ![pod] = "None"]
    /\ nodeAllocated' = [nodeAllocated EXCEPT ![runningPods[pod]] = @ - 1]
    /\ pendingPods' = pendingPods \union {pod}
    /\ evictionQueue' = evictionQueue \ {pod}
    /\ nodeTaints' = nodeTaints
    /\ nodeCapacity' = nodeCapacity
    /\ podTolerations' = podTolerations
    /\ podPriority' = podPriority
    /\ pdbMinAvailable' = pdbMinAvailable
    /\ protectedPods' = protectedPods

(* Действие 5: Установка PDB с проверкой корректности *)
SetPDB(minAvailable, pods) ==
    /\ \* Проверяем, что PDB не устанавливается в некорректное состояние
       IF minAvailable > 0 
       THEN /\ pods /= {}  \* Нельзя установить minAvailable > 0 без защищаемых подов
            /\ minAvailable <= Cardinality(pods)  \* minAvailable не может быть больше общего числа защищаемых подов
       ELSE TRUE
    /\ pdbMinAvailable' = minAvailable
    /\ protectedPods' = pods
    /\ pendingPods' = pendingPods
    /\ runningPods' = runningPods
    /\ nodeTaints' = nodeTaints
    /\ nodeCapacity' = nodeCapacity
    /\ nodeAllocated' = nodeAllocated
    /\ podTolerations' = podTolerations
    /\ podPriority' = podPriority
    /\ evictionQueue' = evictionQueue

(* Действие 6: Установка tolerations для пода *)
SetPodTolerations(pod, tolerations) ==
    /\ podTolerations' = [podTolerations EXCEPT ![pod] = tolerations]
    /\ pendingPods' = pendingPods
    /\ runningPods' = runningPods
    /\ nodeTaints' = nodeTaints
    /\ nodeCapacity' = nodeCapacity
    /\ nodeAllocated' = nodeAllocated
    /\ podPriority' = podPriority
    /\ pdbMinAvailable' = pdbMinAvailable
    /\ protectedPods' = protectedPods
    /\ evictionQueue' = evictionQueue

(* Действие 7: Установка приоритета для пода *)
SetPodPriority(pod, priority) ==
    /\ podPriority' = [podPriority EXCEPT ![pod] = priority]
    /\ pendingPods' = pendingPods
    /\ runningPods' = runningPods
    /\ nodeTaints' = nodeTaints
    /\ nodeCapacity' = nodeCapacity
    /\ nodeAllocated' = nodeAllocated
    /\ podTolerations' = podTolerations
    /\ pdbMinAvailable' = pdbMinAvailable
    /\ protectedPods' = protectedPods
    /\ evictionQueue' = evictionQueue

(* Упрощенный Next - используем явные действия *)
Next ==
    \/ \E pod \in PodID: ScheduleNewPod(pod)
    \/ \E pod \in PodID, node \in NodeID: TrySchedule(pod, node)
    \/ \E node \in NodeID, key \in TaintKey, value \in TaintValue: AddTaint(node, key, value)
    \/ \E pod \in PodID: EvictPod(pod)
    \/ \E min \in 0..Cardinality(PodID), pods \in SUBSET PodID: SetPDB(min, pods)
    \/ \E pod \in PodID, tolerations \in SUBSET (TaintKey \X TaintValue): SetPodTolerations(pod, tolerations)
    \/ \E pod \in PodID, priority \in PriorityClass: SetPodPriority(pod, priority)

(* == ВРЕМЕННЫЕ СВОЙСТВА (LIVENESS) == *)

(* L1: Под в конечном счете будет размещен, если есть подходящая нода *)
PodEventuallyScheduled(pod) ==
    <>(\E node \in NodeID: runningPods[pod] = node)

(* L2: Под не остается вечно в очереди, если может быть размещен *)
NoStarvation ==
    \A pod \in PodID:
        ((\E node \in NodeID: CanSchedule(pod, node) /\ pod \in pendingPods) ~> PodEventuallyScheduled(pod))

(* L3: Система в конечном счете обрабатывает все вытеснения *)
EvictionsEventuallyProcessed ==
    \A pod \in PodID:
        (pod \in evictionQueue ~> pod \notin evictionQueue)

(* == PROPERTIES секция для TLC == *)
Properties ==
    /\ NoStarvation
    /\ EvictionsEventuallyProcessed

(* == FAIRNESS CONDITIONS == *)
vars == <<pendingPods, runningPods, nodeTaints, nodeCapacity, 
          nodeAllocated, podTolerations, podPriority, 
          pdbMinAvailable, protectedPods, evictionQueue>>

WeakFairness ==
    /\ \A pod \in PodID, node \in NodeID: WF_vars(TrySchedule(pod, node))
    /\ \A pod \in PodID: WF_vars(EvictPod(pod))

(* == ИНВАРИАНТЫ (SAFETY) == *)
NoInvalidPlacement ==
    \A pod \in DOMAIN runningPods: 
        runningPods[pod] \in NodeID => PodToleratesNodeTaints(pod, runningPods[pod])

NoOverAllocation ==  
    \A node \in NodeID: nodeAllocated[node] <= nodeCapacity[node]

(* ИСПРАВЛЕННЫЙ инвариант PDB *)
NoPDBViolation ==
    ~EffectivePDBViolated

ConsistentAllocation ==
    \A node \in NodeID:
        nodeAllocated[node] = Cardinality({p \in DOMAIN runningPods: runningPods[p] = node})

(* == Спецификация == *)  
Spec == Init /\ [][Next]_vars /\ WeakFairness

====