import OMAReductions.R_opg_partitioning_planar_digraphs_R1
import Mathlib

/-!
Proof of `opg-partitioning-planar-digraphs.R1.H2`:
A vertex `v` with at most one out-neighbor or at most one in-neighbor can be
colored with the color opposite to that unique neighbor (or `0` if none),
preventing `v` from lying on any monochromatic directed cycle.
-/

namespace OMA.P_opg_partitioning_planar_digraphs_R1_H2

open OMA.S_opg_partitioning_planar_digraphs

private lemma transGen_mono {α : Type} {r s : α → α → Prop}
    (h : ∀ x y, r x y → s x y) {a b : α} (hab : Relation.TransGen r a b) :
    Relation.TransGen s a b := by
  induction hab with
  | single hx => exact Relation.TransGen.single (h _ _ hx)
  | tail _ hy ih => exact Relation.TransGen.tail ih (h _ _ hy)

private lemma transGen_step_mem {V : Type} {r : V → V → Prop} {X : Set V}
    {a b : V} (h : Relation.TransGen (fun x y => x ∈ X ∧ y ∈ X ∧ r x y) a b) :
    a ∈ X ∧ b ∈ X := by
  induction h with
  | single hab => exact ⟨hab.1, hab.2.1⟩
  | tail _ hbc ih => exact ⟨ih.1, hbc.2.1⟩

private lemma transGen_lift_of_ne {V : Type} (G : Digraph V) (v : V) (X : Set V)
    (hv : v ∉ X) {a b : V}
    (h : Relation.TransGen (fun x y => x ∈ X ∧ y ∈ X ∧ G.Adj x y) a b) :
    ∀ (ha : a ≠ v) (hb : b ≠ v),
      Relation.TransGen
        (fun x y : {x : V // x ≠ v} =>
          x.1 ∈ X ∧ y.1 ∈ X ∧ G.Adj x.1 y.1)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | single hab =>
    intro ha hb
    exact Relation.TransGen.single ⟨hab.1, hab.2.1, hab.2.2⟩
  | @tail y z _ hyz ih =>
    intro ha hz
    have hy : y ≠ v := fun heq => hv (heq ▸ hyz.1)
    exact Relation.TransGen.tail (ih ha hy) ⟨hyz.1, hyz.2.1, hyz.2.2⟩

private lemma transGen_lift_no_out {V : Type} (G : Digraph V) (v : V) (X : Set V)
    (hno : ∀ a ∈ X, ¬ G.Adj v a) {a b : V}
    (h : Relation.TransGen (fun x y => x ∈ X ∧ y ∈ X ∧ G.Adj x y) a b) :
    ∀ (ha : a ≠ v) (hb : b ≠ v),
      Relation.TransGen
        (fun x y : {x : V // x ≠ v} =>
          x.1 ∈ X ∧ y.1 ∈ X ∧ G.Adj x.1 y.1)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | single hab =>
    intro ha hb
    exact Relation.TransGen.single ⟨hab.1, hab.2.1, hab.2.2⟩
  | @tail y z _ hyz ih =>
    intro ha hz
    have hy : y ≠ v := fun heq => hno z hyz.2.1 (heq ▸ hyz.2.2)
    exact Relation.TransGen.tail (ih ha hy) ⟨hyz.1, hyz.2.1, hyz.2.2⟩

private lemma transGen_lift_no_in {V : Type} (G : Digraph V) (v : V) (X : Set V)
    (hno : ∀ a ∈ X, ¬ G.Adj a v) {a b : V}
    (h : Relation.TransGen (fun x y => x ∈ X ∧ y ∈ X ∧ G.Adj x y) a b) :
    ∀ (ha : a ≠ v) (hb : b ≠ v),
      Relation.TransGen
        (fun x y : {x : V // x ≠ v} =>
          x.1 ∈ X ∧ y.1 ∈ X ∧ G.Adj x.1 y.1)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | single hab =>
    intro ha hb
    exact Relation.TransGen.single ⟨hab.1, hab.2.1, hab.2.2⟩
  | @tail y z hy hyz ih =>
    intro ha hz
    have hy : y ≠ v := by
      intro heq
      cases hy with
      | single h1 => exact hno a h1.1 (heq ▸ h1.2.2)
      | tail _ h2 => exact hno _ h2.1 (heq ▸ h2.2.2)
    exact Relation.TransGen.tail (ih ha hy) ⟨hyz.1, hyz.2.1, hyz.2.2⟩

private lemma cycle_avoids_no_out {V : Type} (G : Digraph V) (v : V)
    (X : Set V) (hno : ∀ a ∈ X, ¬ G.Adj v a) :
    ∀ a ∈ X, ¬ Relation.TransGen (fun x y => x ∈ X ∧ y ∈ X ∧ G.Adj x y) v a := by
  intro a ha h
  induction h with
  | @single b hstep => exact hno b hstep.2.1 hstep.2.2
  | @tail y z hy _ ih => exact ih (transGen_step_mem hy).2

private lemma cycle_avoids_no_in {V : Type} (G : Digraph V) (v : V)
    (X : Set V) (hno : ∀ a ∈ X, ¬ G.Adj a v) :
    ∀ a ∈ X, ¬ Relation.TransGen (fun x y => x ∈ X ∧ y ∈ X ∧ G.Adj x y) a v := by
  intro a ha h
  cases h with
  | single hstep => exact hno a ha hstep.2.2
  | @tail y _ _ hyz => exact hno y hyz.1 hyz.2.2

theorem h2_proof : OMA.R_opg_partitioning_planar_digraphs_R1.H2 := by
  classical
  intro V _ G v ho hdeg ⟨c0, hc0⟩
  have hvv : ¬ G.Adj v v := fun h => ho v v h h
  rcases hdeg with hout | hin
  · have aux : ∀ cv : Fin 2,
        (∀ a, (if hx : a = v then cv else c0 ⟨a, hx⟩) = cv → ¬ G.Adj v a) →
        ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i} := by
      intro cv hno
      let c : V → Fin 2 := fun x => if hx : x = v then cv else c0 ⟨x, hx⟩
      refine ⟨c, fun i w hw hcyc => ?_⟩
      by_cases hci : i = cv
      · subst hci
        have hwv : w ≠ v := fun heq => cycle_avoids_no_out G v {x | c x = i}
          (fun a ha => hno a ha) w hw (heq ▸ hcyc)
        have hsub := transGen_lift_no_out G v {x | c x = i}
          (fun a ha => hno a ha) hcyc hwv hwv
        have hc0w : c0 ⟨w, hwv⟩ = i := by simpa [c, hwv] using hw
        refine hc0 i ⟨w, hwv⟩ hc0w ?_
        exact transGen_mono (fun x y ⟨hx, hy, hadj⟩ => ⟨by simpa [c, x.2] using hx, by simpa [c, y.2] using hy, hadj⟩) hsub
      · have hvnot : v ∉ {x | c x = i} := by simp [c, Ne.symm hci]
        have hwv : w ≠ v := fun heq => hvnot (heq ▸ hw)
        have hsub := transGen_lift_of_ne G v {x | c x = i} hvnot hcyc hwv hwv
        have hc0w : c0 ⟨w, hwv⟩ = i := by simpa [c, hwv] using hw
        refine hc0 i ⟨w, hwv⟩ hc0w ?_
        exact transGen_mono (fun x y ⟨hx, hy, hadj⟩ => ⟨by simpa [c, x.2] using hx, by simpa [c, y.2] using hy, hadj⟩) hsub
    by_cases hex : ∃ u : {x : V // x ≠ v}, G.Adj v u.1
    · obtain ⟨u, hu⟩ := hex
      refine aux (1 - c0 u) (fun a ha hadj => ?_)
      have hav : a ≠ v := fun heq => hvv (heq ▸ hadj)
      have hau : a = u.1 := hout a u.1 hadj hu
      have hca : c0 u = 1 - c0 u := by
        have ha' : (if hx : u.1 = v then 1 - c0 u else c0 ⟨u.1, hx⟩) = 1 - c0 u := hau ▸ ha
        simpa [dif_neg u.2] using ha'
      omega
    · refine aux 0 (fun a _ hadj => ?_)
      have hav : a ≠ v := fun heq => hvv (heq ▸ hadj)
      exact hex ⟨⟨a, hav⟩, hadj⟩
  · have aux : ∀ cv : Fin 2,
        (∀ a, (if hx : a = v then cv else c0 ⟨a, hx⟩) = cv → ¬ G.Adj a v) →
        ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i} := by
      intro cv hno
      let c : V → Fin 2 := fun x => if hx : x = v then cv else c0 ⟨x, hx⟩
      refine ⟨c, fun i w hw hcyc => ?_⟩
      by_cases hci : i = cv
      · subst hci
        have hwv : w ≠ v := fun heq => cycle_avoids_no_in G v {x | c x = i}
          (fun a ha => hno a ha) w hw (heq ▸ hcyc)
        have hsub := transGen_lift_no_in G v {x | c x = i}
          (fun a ha => hno a ha) hcyc hwv hwv
        have hc0w : c0 ⟨w, hwv⟩ = i := by simpa [c, hwv] using hw
        refine hc0 i ⟨w, hwv⟩ hc0w ?_
        exact transGen_mono (fun x y ⟨hx, hy, hadj⟩ => ⟨by simpa [c, x.2] using hx, by simpa [c, y.2] using hy, hadj⟩) hsub
      · have hvnot : v ∉ {x | c x = i} := by simp [c, Ne.symm hci]
        have hwv : w ≠ v := fun heq => hvnot (heq ▸ hw)
        have hsub := transGen_lift_of_ne G v {x | c x = i} hvnot hcyc hwv hwv
        have hc0w : c0 ⟨w, hwv⟩ = i := by simpa [c, hwv] using hw
        refine hc0 i ⟨w, hwv⟩ hc0w ?_
        exact transGen_mono (fun x y ⟨hx, hy, hadj⟩ => ⟨by simpa [c, x.2] using hx, by simpa [c, y.2] using hy, hadj⟩) hsub
    by_cases hex : ∃ u : {x : V // x ≠ v}, G.Adj u.1 v
    · obtain ⟨u, hu⟩ := hex
      refine aux (1 - c0 u) (fun a ha hadj => ?_)
      have hav : a ≠ v := fun heq => hvv (heq ▸ hadj)
      have hau : a = u.1 := hin a u.1 hadj hu
      have hca : c0 u = 1 - c0 u := by
        have ha' : (if hx : u.1 = v then 1 - c0 u else c0 ⟨u.1, hx⟩) = 1 - c0 u := hau ▸ ha
        simpa [dif_neg u.2] using ha'
      omega
    · refine aux 0 (fun a _ hadj => ?_)
      have hav : a ≠ v := fun heq => hvv (heq ▸ hadj)
      exact hex ⟨⟨a, hav⟩, hadj⟩

end OMA.P_opg_partitioning_planar_digraphs_R1_H2

theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1.H2 :=
  OMA.P_opg_partitioning_planar_digraphs_R1_H2.h2_proof
