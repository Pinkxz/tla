------------------------- MODULE AtomicsWorkers -------------------------
(* Modelo de main14.2.js + worker14.2.js.
   view0 = view[0] (sinal), view1 = view[1] (contador compartilhado).
   Atomics.wait/notify NAO sao locks: wait so bloqueia se view0 = 0;
   notify so acorda quem ja esta bloqueado. *)
EXTENDS Integers, FiniteSets

CONSTANTS Workers,    \* conjunto de workers (no codigo real: 9)
          MainIters,  \* iteracoes do laco da main (real: 90000)
          Iters       \* iteracoes do laco de cada worker (real: 10000)

VARIABLES view0, view1,
          mainPc,          \* ponto de execucao da main
          mainLeft,        \* iteracoes restantes do laco da main
          workerPc,        \* ponto de execucao de cada worker
          workerLeft,      \* iteracoes restantes do laco de cada worker
          workerRead,      \* valor de view[1] lido por cada worker
          blockedWorkers   \* workers parados em Atomics.wait

vars == <<view0, view1, mainPc, mainLeft,
          workerPc, workerLeft, workerRead, blockedWorkers>>

Init ==
    /\ view0 = 0
    /\ view1 = 0
    /\ mainPc = "loop"
    /\ mainLeft = MainIters
    /\ workerPc = [w \in Workers |-> "wait"]   \* ja receberam o buffer
    /\ workerLeft = [w \in Workers |-> Iters]
    /\ workerRead = [w \in Workers |-> 0]
    /\ blockedWorkers = {}

-----------------------------------------------------------------------------
(* THREAD PRINCIPAL: laco view[1]++, depois store(view[0] = 1) e notify *)

MainIncrement ==
    /\ mainPc = "loop"
    /\ mainLeft > 0
    /\ view1' = view1 + 1
    /\ mainLeft' = mainLeft - 1
    /\ UNCHANGED <<view0, mainPc, workerPc, workerLeft, workerRead, blockedWorkers>>

MainEndLoop ==
    /\ mainPc = "loop"
    /\ mainLeft = 0
    /\ mainPc' = "store"
    /\ UNCHANGED <<view0, view1, mainLeft, workerPc, workerLeft, workerRead, blockedWorkers>>

MainSetSignal ==
    /\ mainPc = "store"
    /\ view0' = 1
    /\ mainPc' = "notify"
    /\ UNCHANGED <<view1, mainLeft, workerPc, workerLeft, workerRead, blockedWorkers>>

\* notify sem contagem: acorda TODOS os workers bloqueados
MainNotifyAll ==
    /\ mainPc = "notify"
    /\ mainPc' = "done"
    /\ workerPc' = [w \in Workers |-> IF w \in blockedWorkers THEN "reset" ELSE workerPc[w]]
    /\ blockedWorkers' = {}
    /\ UNCHANGED <<view0, view1, mainLeft, workerLeft, workerRead>>

-----------------------------------------------------------------------------
(* WORKERS: wait, store(view[0] = 0), laco view[1]--, store(view[0] = 1), notify *)

\* bloqueia so se view0 = 0; senao retorna na hora ("not-equal")
Wait(w) ==
    /\ workerPc[w] = "wait"
    /\ IF view0 = 0
         THEN /\ workerPc' = [workerPc EXCEPT ![w] = "blocked"]
              /\ blockedWorkers' = blockedWorkers \cup {w}
         ELSE /\ workerPc' = [workerPc EXCEPT ![w] = "reset"]
              /\ UNCHANGED blockedWorkers
    /\ UNCHANGED <<view0, view1, mainPc, mainLeft, workerLeft, workerRead>>

ResetSignal(w) ==
    /\ workerPc[w] = "reset"
    /\ view0' = 0
    /\ workerPc' = [workerPc EXCEPT ![w] = "read"]
    /\ UNCHANGED <<view1, mainPc, mainLeft, workerLeft, workerRead, blockedWorkers>>

\* view[1] = view[1] - 1 NAO e atomico: primeiro le, depois escreve
ReadCounter(w) ==
    /\ workerPc[w] = "read"
    /\ workerLeft[w] > 0
    /\ workerRead' = [workerRead EXCEPT ![w] = view1]
    /\ workerPc' = [workerPc EXCEPT ![w] = "write"]
    /\ UNCHANGED <<view0, view1, mainPc, mainLeft, workerLeft, blockedWorkers>>

WriteCounter(w) ==
    /\ workerPc[w] = "write"
    /\ view1' = workerRead[w] - 1
    /\ workerLeft' = [workerLeft EXCEPT ![w] = @ - 1]
    /\ workerPc' = [workerPc EXCEPT ![w] = "read"]
    /\ UNCHANGED <<view0, mainPc, mainLeft, workerRead, blockedWorkers>>

EndLoop(w) ==
    /\ workerPc[w] = "read"
    /\ workerLeft[w] = 0
    /\ workerPc' = [workerPc EXCEPT ![w] = "signal"]
    /\ UNCHANGED <<view0, view1, mainPc, mainLeft, workerLeft, workerRead, blockedWorkers>>

SetSignal(w) ==
    /\ workerPc[w] = "signal"
    /\ view0' = 1
    /\ workerPc' = [workerPc EXCEPT ![w] = "notify"]
    /\ UNCHANGED <<view1, mainPc, mainLeft, workerLeft, workerRead, blockedWorkers>>

\* notify com contagem 1: acorda no maximo um bloqueado (escolha nao deterministica)
NotifyOne(w) ==
    /\ workerPc[w] = "notify"
    /\ \/ /\ blockedWorkers # {}
          /\ \E v \in blockedWorkers :
               /\ workerPc' = [workerPc EXCEPT ![w] = "done", ![v] = "reset"]
               /\ blockedWorkers' = blockedWorkers \ {v}
       \/ /\ blockedWorkers = {}
          /\ workerPc' = [workerPc EXCEPT ![w] = "done"]
          /\ UNCHANGED blockedWorkers
    /\ UNCHANGED <<view0, view1, mainPc, mainLeft, workerLeft, workerRead>>

-----------------------------------------------------------------------------
Main == MainIncrement \/ MainEndLoop \/ MainSetSignal \/ MainNotifyAll

Worker(w) ==
    \/ Wait(w) \/ ResetSignal(w)
    \/ ReadCounter(w) \/ WriteCounter(w) \/ EndLoop(w)
    \/ SetSignal(w) \/ NotifyOne(w)

Next == Main \/ \E w \in Workers : Worker(w)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* PROPRIEDADES *)

\* workers dentro do laco que escreve em view[1]
WorkersWriting == {w \in Workers : workerPc[w] \in {"read", "write"}}

\* "Apenas um worker por vez deve acessar view[1] para escrita"
ExclusaoMutua == Cardinality(WorkersWriting) <= 1

\* Consequencia: ao terminar, view[1] deveria ter o saldo esperado
\* (no codigo real: 90000 - 9 * 10000 = 0)
Terminou == mainPc = "done" /\ \A w \in Workers : workerPc[w] = "done"
Esperado == MainIters - Cardinality(Workers) * Iters
ContadorFinal == Terminou => view1 = Esperado
=========================================================================
