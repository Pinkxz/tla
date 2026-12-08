------------------------- MODULE AtomicsWorkers -------------------------
(* Modelo de main14.2.js + worker14.2.js.
   view0 = view[0] (sinal), view1 = view[1] (contador compartilhado).
   Atomics.wait/notify NAO sao locks: wait so bloqueia se view0 = 0;
   notify so acorda quem ja esta bloqueado. *)
EXTENDS Naturals, FiniteSets

CONSTANTS Workers,  \* conjunto de workers (no codigo real: 9)
          MainIters, \* iteracoes do laco da main (real: 90000)
          Iters      \* iteracoes do laco de cada worker (real: 10000)

VARIABLES view0, view1,
          mpc,      \* pc da mains
          mx,       \* contador do laco da main
          pc,       \* pc de cada worker
          wx,       \* contador do laco de cada worker
          tmp,      \* registrador local do read-modify-write de view[1]
          waiters   \* workers bloqueados em Atomics.wait(view,0,...)

vars == <<view0, view1, mpc, mx, pc, wx, tmp, waiters>>

Init == /\ view0 = 0 /\ view1 = 0
        /\ mpc = "loop" /\ mx = MainIters
        /\ pc = [w \in Workers |-> "wait"]   \* ja receberam o buffer
        /\ wx = [w \in Workers |-> Iters]
        /\ tmp = [w \in Workers |-> 0]
        /\ waiters = {}

(* ---------------- main ---------------- *)
MainInc == /\ mpc = "loop" /\ mx > 0
           /\ view1' = view1 + 1 /\ mx' = mx - 1
           /\ UNCHANGED <<view0, mpc, pc, wx, tmp, waiters>>
MainExitLoop == /\ mpc = "loop" /\ mx = 0 /\ mpc' = "store"
                /\ UNCHANGED <<view0, view1, mx, pc, wx, tmp, waiters>>
MainStore == /\ mpc = "store" /\ view0' = 1 /\ mpc' = "notify"
             /\ UNCHANGED <<view1, mx, pc, wx, tmp, waiters>>
\* Atomics.notify(view,0): count = +Infinity -> acorda TODOS os bloqueados
MainNotify == /\ mpc = "notify" /\ mpc' = "done"
              /\ pc' = [w \in Workers |-> IF w \in waiters THEN "reset" ELSE pc[w]]
              /\ waiters' = {}
              /\ UNCHANGED <<view0, view1, mx, wx, tmp>>

(* ---------------- workers ---------------- *)
\* Atomics.wait(view,0,0): bloqueia SE view0 = 0; senao retorna "not-equal"
Wait(w) == /\ pc[w] = "wait"
           /\ IF view0 = 0
                THEN /\ pc' = [pc EXCEPT ![w] = "blocked"]
                     /\ waiters' = waiters \cup {w}
                ELSE /\ pc' = [pc EXCEPT ![w] = "reset"]
                     /\ UNCHANGED waiters
           /\ UNCHANGED <<view0, view1, mpc, mx, wx, tmp>>
Reset(w) == /\ pc[w] = "reset"
            /\ view0' = 0 /\ pc' = [pc EXCEPT ![w] = "rd"]
            /\ UNCHANGED <<view1, mpc, mx, wx, tmp, waiters>>
\* view[1] = view[1] - 1  (NAO atomico: leitura e escrita separadas)
Rd(w) == /\ pc[w] = "rd" /\ wx[w] > 0
         /\ tmp' = [tmp EXCEPT ![w] = view1]
         /\ pc' = [pc EXCEPT ![w] = "wr"]
         /\ UNCHANGED <<view0, view1, mpc, mx, wx, waiters>>
Wr(w) == /\ pc[w] = "wr"
         /\ view1' = tmp[w] - 1
         /\ wx' = [wx EXCEPT ![w] = @ - 1]
         /\ pc' = [pc EXCEPT ![w] = "rd"]
         /\ UNCHANGED <<view0, mpc, mx, tmp, waiters>>
LoopExit(w) == /\ pc[w] = "rd" /\ wx[w] = 0
               /\ pc' = [pc EXCEPT ![w] = "sig"]
               /\ UNCHANGED <<view0, view1, mpc, mx, wx, tmp, waiters>>
Sig(w) == /\ pc[w] = "sig" /\ view0' = 1
          /\ pc' = [pc EXCEPT ![w] = "ntf"]
          /\ UNCHANGED <<view1, mpc, mx, wx, tmp, waiters>>
\* Atomics.notify(view,0,1): acorda no maximo 1 bloqueado (escolha nao deterministica)
Ntf(w) == /\ pc[w] = "ntf"
          /\ \/ /\ waiters # {}
                /\ \E v \in waiters :
                     /\ pc' = [pc EXCEPT ![w] = "done", ![v] = "reset"]
                     /\ waiters' = waiters \ {v}
             \/ /\ waiters = {}
                /\ pc' = [pc EXCEPT ![w] = "done"]
                /\ UNCHANGED waiters
          /\ UNCHANGED <<view0, view1, mpc, mx, wx, tmp>>

Next == \/ MainInc \/ MainExitLoop \/ MainStore \/ MainNotify
        \/ \E w \in Workers : Wait(w) \/ Reset(w) \/ Rd(w) \/ Wr(w)
                              \/ LoopExit(w) \/ Sig(w) \/ Ntf(w)
Spec == Init /\ [][Next]_vars

(* ---------------- propriedades ---------------- *)
WritingRegion == {w \in Workers : pc[w] \in {"rd", "wr"}}

\* "Apenas um worker por vez deve acessar view[1] para escrita"
ExclusaoMutua == Cardinality(WritingRegion) <= 1

\* Consequencia observavel (so vale no estado final): contador volta a 0
ContadorFinal == (mpc = "done" /\ \A w \in Workers : pc[w] = "done") => view1 = 0
=========================================================================
