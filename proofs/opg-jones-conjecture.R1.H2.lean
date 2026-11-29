import OMAReductions.R_opg_jones_conjecture_R1
import Mathlib

/-!
Proof of `opg-jones-conjecture.R1.H2`:
Deleting a bridge `e` from `G` preserves all cycles (by `SimpleGraph.IsBridge.notMem_edges_of_isCycle`),
so it preserves both `feedbackVertexNumber` and `cyclePackingNumber`.
-/

namespace OMA.P_opg_jones_conjecture_R1_H2

open SimpleGraph OMA.S_opg_jones_conjecture

private lemma lift_cycle_deleteEdges {V : Type} {G : SimpleGraph V} {e : Sym2 V}
    (he : G.IsBridge e) {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    ∃ q : (G.deleteEdges {e}).Walk v v, q.IsCycle ∧ q.support = p.support := by
  have hnot : e ∉ p.edges := he.notMem_edges_of_isCycle hp
  let q : (G.deleteEdges {e}).Walk v v :=
    p.transfer (G.deleteEdges {e}) fun e' he' => by
      induction e' using Sym2.ind with
      | _ u w => exact ⟨p.adj_of_mem_edges he', fun h => hnot (h.1 ▸ he')⟩
  refine ⟨q, ?_, ?_⟩
  · exact hp.transfer _
  · exact Walk.support_transfer _ _

private lemma map_cycle_deleteEdges {V : Type} {G : SimpleGraph V} {e : Sym2 V}
    {v : V} (q : (G.deleteEdges {e}).Walk v v) (hq : q.IsCycle) :
    ∃ p : G.Walk v v, p.IsCycle ∧ p.support = q.support := by
  let p : G.Walk v v := q.map (Hom.ofLE (G.deleteEdges_le {e}))
  refine ⟨p, ?_, ?_⟩
  · exact hq.map Function.injective_id
  · simp [p]

theorem h2_proof : OMA.R_opg_jones_conjecture_R1.H2 := by
  intro V _ G e _ he
  constructor
  · dsimp only [feedbackVertexNumber]
    congr 1
    ext k
    constructor
    · rintro ⟨X, hX, hac⟩
      refine ⟨X, hX, fun v p hp => ?_⟩
      exact hac (p.map ⟨id, fun {a b} (h : ((G.deleteEdges {e}).induce ((X : Set V)ᶜ)).Adj a b) => h.1⟩)
        (hp.map Function.injective_id)
    · rintro ⟨X, hX, hac⟩
      refine ⟨X, hX, fun v p hp => ?_⟩
      let f : ((G.induce ((X : Set V)ᶜ)) →g G) := (Embedding.induce ((X : Set V)ᶜ)).toHom
      let p' : G.Walk v.1 v.1 := p.map f
      have hp' : p'.IsCycle := hp.map Subtype.val_injective
      have hnot : e ∉ p'.edges := he.notMem_edges_of_isCycle hp'
      have hsub : ∀ e' ∈ p.edges, e' ∈ ((G.deleteEdges {e}).induce ((X : Set V)ᶜ)).edgeSet := by
        intro e' he'
        induction e' using Sym2.ind with
        | _ u w =>
          refine ⟨p.adj_of_mem_edges he', fun h => hnot ?_⟩
          have hmem : s(u.1, w.1) ∈ p'.edges := by
            dsimp only [p']
            erw [Walk.edges_map, List.mem_map]
            exact ⟨s(u, w), he', rfl⟩
          rw [← h.1]
          exact hmem
      exact hac (p.transfer _ hsub) (hp.transfer _)
  · dsimp only [cyclePackingNumber]
    congr 1
    ext k
    constructor
    · rintro ⟨c, hc, hdisj⟩
      refine ⟨fun i => ⟨(c i).1, (map_cycle_deleteEdges (c i).2 (hc i)).choose⟩, ?_, ?_⟩
      · intro i
        exact (map_cycle_deleteEdges (c i).2 (hc i)).choose_spec.1
      · intro i j hij v hv
        have hsupp_i := (map_cycle_deleteEdges (c i).2 (hc i)).choose_spec.2
        have hsupp_j := (map_cycle_deleteEdges (c j).2 (hc j)).choose_spec.2
        rw [hsupp_i] at hv
        rw [hsupp_j]
        exact hdisj i j hij v hv
    · rintro ⟨c, hc, hdisj⟩
      refine ⟨fun i => ⟨(c i).1, (lift_cycle_deleteEdges he (c i).2 (hc i)).choose⟩, ?_, ?_⟩
      · intro i
        exact (lift_cycle_deleteEdges he (c i).2 (hc i)).choose_spec.1
      · intro i j hij v hv
        have hsupp_i := (lift_cycle_deleteEdges he (c i).2 (hc i)).choose_spec.2
        have hsupp_j := (lift_cycle_deleteEdges he (c j).2 (hc j)).choose_spec.2
        rw [hsupp_i] at hv
        rw [hsupp_j]
        exact hdisj i j hij v hv

end OMA.P_opg_jones_conjecture_R1_H2

theorem OMA.solution : OMA.R_opg_jones_conjecture_R1.H2 :=
  OMA.P_opg_jones_conjecture_R1_H2.h2_proof
