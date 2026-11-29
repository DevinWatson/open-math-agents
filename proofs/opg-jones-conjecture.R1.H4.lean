import OMAReductions.R_opg_jones_conjecture_R1
import Mathlib

/-!
Proof of `opg-jones-conjecture.R1.H4`:
When `S` and `Sᶜ` have no crossing edges in `G`, feedback vertex sets on `G.induce S`
and `G.induce Sᶜ` unite to a feedback vertex set of `G`, and vertex-disjoint cycle
packings on `G.induce S` and `G.induce Sᶜ` concatenate into a cycle packing of `G`.
-/

namespace OMA.P_opg_jones_conjecture_R1_H4

open SimpleGraph OMA.S_opg_jones_conjecture

private lemma sym2_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf h1, hf h2]
      · rw [hf h1, hf h2, Sym2.eq_swap]

private lemma feedback_nonempty {V : Type} [Fintype V] (G : SimpleGraph V) :
    {k | ∃ X : Finset V, X.card = k ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic}.Nonempty := by
  refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, fun v p hp => ?_⟩
  exfalso
  exact v.2 (by simp)

private lemma packing_bddAbove {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove {k | HasCyclePacking G k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨c, hc, hdisj⟩
  have hinj : Function.Injective (fun i : Fin k => (c i).1) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hnot : (c i).1 ∉ (c j).2.support := hdisj i j hne _ (Walk.start_mem_support _)
    have hmem_j : (c j).1 ∈ (c j).2.support := Walk.start_mem_support _
    exact hnot (by rw [hij]; exact hmem_j)
  simpa using Fintype.card_le_of_injective _ hinj

private lemma packing_nonempty {V : Type} (G : SimpleGraph V) :
    {k | HasCyclePacking G k}.Nonempty :=
  ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private lemma lift_walk_sub {V : Type} {G : SimpleGraph V} {T : Set V}
    (hclosed : ∀ u ∈ T, ∀ v ∈ Tᶜ, ¬ G.Adj u v)
    {X : Finset V} {XT : Finset T}
    (hsub : ∀ a : T, a.1 ∈ (X : Set V)ᶜ → a ∈ (XT : Set T)ᶜ)
    {a b : {x : V // x ∈ (X : Set V)ᶜ}}
    (p : (G.induce ((X : Set V)ᶜ)).Walk a b)
    (ha : a.1 ∈ T) (hb : b.1 ∈ T) :
    ∃ q : ((G.induce T).induce ((XT : Set T)ᶜ)).Walk
      ⟨⟨a.1, ha⟩, hsub ⟨a.1, ha⟩ a.2⟩ ⟨⟨b.1, hb⟩, hsub ⟨b.1, hb⟩ b.2⟩,
      q.support.map (fun z => z.1.1) = p.support.map Subtype.val ∧
      q.edges.map (Sym2.map fun z => z.1.1) = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil =>
    exact ⟨.nil, rfl, rfl⟩
  | @cons u w z huw pwz ih =>
    have hw : w.1 ∈ T := by
      by_contra hwnot
      exact hclosed u.1 ha w.1 hwnot huw
    obtain ⟨q, hsupp, hedges⟩ := ih hw hb
    have hadj : ((G.induce T).induce ((XT : Set T)ᶜ)).Adj
        ⟨⟨u.1, ha⟩, hsub ⟨u.1, ha⟩ u.2⟩ ⟨⟨w.1, hw⟩, hsub ⟨w.1, hw⟩ w.2⟩ := huw
    refine ⟨.cons hadj q, ?_, ?_⟩
    · simp only [Walk.support_cons, List.map_cons]
      rw [hsupp]
    · simp only [Walk.edges_cons, List.map_cons, Sym2.map_mk]
      rw [hedges]

private lemma isCycle_of_lift {α β γ : Type} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {f : α → γ} {g : β → γ} (hg : Function.Injective g)
    {v : α} {w : β} {q : G₁.Walk v v} {p : G₂.Walk w w}
    (hp : p.IsCycle)
    (hsupp : q.support.map f = p.support.map g)
    (hedges : q.edges.map (Sym2.map f) = p.edges.map (Sym2.map g)) : q.IsCycle := by
  have htrail : q.IsTrail := by
    rw [Walk.isTrail_def]
    have hp_nodup : (p.edges.map (Sym2.map g)).Nodup :=
      hp.edges_nodup.map (sym2_map_inj hg)
    rw [← hedges] at hp_nodup
    exact List.Nodup.of_map (Sym2.map f) hp_nodup
  have hne : q ≠ .nil := by
    intro hnil
    subst hnil
    have hlen : (p.support.map g).length = 1 := by
      simpa using congrArg List.length hsupp.symm
    rw [List.length_map] at hlen
    exact hp.ne_nil (by
      cases p with
      | nil => rfl
      | cons _ _ => simp at hlen)
  have hnodup : q.support.tail.Nodup := by
    have hp_nodup : (p.support.tail.map g).Nodup := hp.support_nodup.map hg
    have hmap : q.support.tail.map f = p.support.tail.map g := by
      cases hqs : q.support with
      | nil => simp [Walk.support_ne_nil] at hqs
      | cons x xs =>
        cases hps : p.support with
        | nil => simp [Walk.support_ne_nil] at hps
        | cons y ys =>
          rw [hqs, hps] at hsupp
          simp only [List.map_cons, List.tail_cons] at hsupp ⊢
          exact (List.cons.inj hsupp).2
    exact List.Nodup.of_map f (hmap ▸ hp_nodup)
  exact ⟨⟨htrail, hne⟩, hnodup⟩

theorem h4_proof : OMA.R_opg_jones_conjecture_R1.H4 := by
  classical
  intro V _ G S hno
  have hno' : ∀ u ∈ Sᶜ, ∀ v ∈ (Sᶜ)ᶜ, ¬ G.Adj u v := by
    intro u hu v hv hadj
    rw [compl_compl] at hv
    exact hno v hv u hu hadj.symm
  constructor
  · obtain ⟨X1, hX1_card, hX1_ac⟩ := Nat.sInf_mem (feedback_nonempty (G.induce S))
    obtain ⟨X2, hX2_card, hX2_ac⟩ := Nat.sInf_mem (feedback_nonempty (G.induce Sᶜ))
    let f1 : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let f2 : ↥Sᶜ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let X : Finset V := X1.map f1 ∪ X2.map f2
    have hcard : X.card ≤ X1.card + X2.card :=
      (Finset.card_union_le _ _).trans (by simp [Finset.card_map])
    have hsub1 : ∀ a : ↥S, a.1 ∈ (X : Set V)ᶜ → a ∈ (X1 : Set S)ᶜ := by
      intro a ha hmem
      apply ha
      simp only [X, Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Function.Embedding.coeFn_mk, f1]
      exact Or.inl ⟨a, hmem, rfl⟩
    have hsub2 : ∀ a : ↥Sᶜ, a.1 ∈ (X : Set V)ᶜ → a ∈ (X2 : Set (↥Sᶜ))ᶜ := by
      intro a ha hmem
      apply ha
      simp only [X, Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Function.Embedding.coeFn_mk, f2]
      exact Or.inr ⟨a, hmem, rfl⟩
    have hac : (G.induce ((X : Set V)ᶜ)).IsAcyclic := by
      intro v p hp
      by_cases hvS : v.1 ∈ S
      · obtain ⟨q, hsupp, hedges⟩ := lift_walk_sub hno hsub1 p hvS hvS
        exact hX1_ac q (isCycle_of_lift Subtype.val_injective hp hsupp hedges)
      · obtain ⟨q, hsupp, hedges⟩ := lift_walk_sub hno' hsub2 p hvS hvS
        exact hX2_ac q (isCycle_of_lift Subtype.val_injective hp hsupp hedges)
    have hle : feedbackVertexNumber G ≤ X.card := Nat.sInf_le ⟨X, rfl, hac⟩
    exact hle.trans (by rw [hX1_card, hX2_card] at hcard; exact hcard)
  · have hne1 : {k | HasCyclePacking (G.induce S) k}.Nonempty := packing_nonempty (G.induce S)
    have hbdd1 : BddAbove {k | HasCyclePacking (G.induce S) k} := packing_bddAbove (G.induce S)
    have hne2 : {k | HasCyclePacking (G.induce Sᶜ) k}.Nonempty := packing_nonempty (G.induce Sᶜ)
    have hbdd2 : BddAbove {k | HasCyclePacking (G.induce Sᶜ) k} := packing_bddAbove (G.induce Sᶜ)
    obtain ⟨c1, hc1, hd1⟩ := Nat.sSup_mem hne1 hbdd1
    obtain ⟨c2, hc2, hd2⟩ := Nat.sSup_mem hne2 hbdd2
    let k1 := sSup {k | HasCyclePacking (G.induce S) k}
    let k2 := sSup {k | HasCyclePacking (G.induce Sᶜ) k}
    let e := finSumFinEquiv (m := k1) (n := k2)
    let c : Fin (k1 + k2) → Σ v : V, G.Walk v v := fun idx =>
      match e.symm idx with
      | Sum.inl i => ⟨(c1 i).1.1, (c1 i).2.map (Embedding.induce S).toHom⟩
      | Sum.inr j => ⟨(c2 j).1.1, (c2 j).2.map (Embedding.induce Sᶜ).toHom⟩
    have hpack : HasCyclePacking G (k1 + k2) := by
      refine ⟨c, ?_, ?_⟩
      · intro idx
        dsimp [c]
        cases h : e.symm idx with
        | inl i => exact (hc1 i).map Subtype.val_injective
        | inr j => exact (hc2 j).map Subtype.val_injective
      · intro idx1 idx2 hne v hv1 hv2
        have hne' : e.symm idx1 ≠ e.symm idx2 := fun h => hne (e.symm.injective h)
        dsimp [c] at hv1 hv2
        cases h1 : e.symm idx1 with
        | inl i1 =>
          rw [h1] at hv1
          dsimp only at hv1
          erw [Walk.support_map, List.mem_map] at hv1
          obtain ⟨u1, hu1, hu1_eq⟩ := hv1
          cases h2 : e.symm idx2 with
          | inl i2 =>
            rw [h2] at hv2
            dsimp only at hv2
            erw [Walk.support_map, List.mem_map] at hv2
            obtain ⟨u2, hu2, hu2_eq⟩ := hv2
            have hi : i1 ≠ i2 := fun heq => hne' (by rw [h1, h2, heq])
            have hu_eq : u1 = u2 := Subtype.ext (hu1_eq.trans hu2_eq.symm)
            exact hd1 i1 i2 hi u1 hu1 (hu_eq ▸ hu2)
          | inr j2 =>
            rw [h2] at hv2
            dsimp only at hv2
            erw [Walk.support_map, List.mem_map] at hv2
            obtain ⟨u2, _, hu2_eq⟩ := hv2
            exact u2.2 ((show u1.1 = u2.1 from hu1_eq.trans hu2_eq.symm) ▸ u1.2)
        | inr j1 =>
          rw [h1] at hv1
          dsimp only at hv1
          erw [Walk.support_map, List.mem_map] at hv1
          obtain ⟨u1, hu1, hu1_eq⟩ := hv1
          cases h2 : e.symm idx2 with
          | inl i2 =>
            rw [h2] at hv2
            dsimp only at hv2
            erw [Walk.support_map, List.mem_map] at hv2
            obtain ⟨u2, _, hu2_eq⟩ := hv2
            exact u1.2 ((show u2.1 = u1.1 from hu2_eq.trans hu1_eq.symm) ▸ u2.2)
          | inr j2 =>
            rw [h2] at hv2
            dsimp only at hv2
            erw [Walk.support_map, List.mem_map] at hv2
            obtain ⟨u2, hu2, hu2_eq⟩ := hv2
            have hj : j1 ≠ j2 := fun heq => hne' (by rw [h1, h2, heq])
            have hu_eq : u1 = u2 := Subtype.ext (hu1_eq.trans hu2_eq.symm)
            exact hd2 j1 j2 hj u1 hu1 (hu_eq ▸ hu2)
    exact le_csSup (packing_bddAbove G) hpack

end OMA.P_opg_jones_conjecture_R1_H4

theorem OMA.solution : OMA.R_opg_jones_conjecture_R1.H4 :=
  OMA.P_opg_jones_conjecture_R1_H4.h4_proof
