import OMAReductions.R_opg_partitioning_planar_digraphs_R1
import Mathlib

/-!
Proof of `opg-partitioning-planar-digraphs.R1.H3`:
If `G` is not strongly connected, choose `u, v` with `v` unreachable from `u`.
Then the reachable set `S` from `u` and its complement `Sᶜ` are both proper
vertex subsets with no arcs from `S` to `Sᶜ`. Coloring `S` and `Sᶜ`
independently yields a valid 2-coloring of `G`.
-/

namespace OMA.P_opg_partitioning_planar_digraphs_R1_H3

open OMA.S_opg_partitioning_planar_digraphs

private lemma transGen_mono {α : Type} {r s : α → α → Prop}
    (h : ∀ x y, r x y → s x y) {a b : α} (hab : Relation.TransGen r a b) :
    Relation.TransGen s a b := by
  induction hab with
  | single hx => exact Relation.TransGen.single (h _ _ hx)
  | tail _ hy ih => exact Relation.TransGen.tail ih (h _ _ hy)

private lemma reach_closed {V : Type} (G : Digraph V) (S : Set V)
    (hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S)
    {a b : V} {X : Set V}
    (h : Relation.TransGen (fun x y => x ∈ X ∧ y ∈ X ∧ G.Adj x y) a b) :
    a ∈ S → b ∈ S := by
  induction h with
  | single hab => intro ha; exact hclosed _ _ ha hab.2.2
  | @tail y z _ hyz ih => intro ha; exact hclosed _ _ (ih ha) hyz.2.2

private lemma transGen_in_closed {V : Type} (G : Digraph V) (S : Set V)
    (hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S) {X : Set V}
    {a b : V} (ha : a ∈ S)
    (h : Relation.TransGen (fun x y => x ∈ X ∧ y ∈ X ∧ G.Adj x y) a b) :
    ∀ hb : b ∈ S,
      Relation.TransGen
        (fun x y : S => x.1 ∈ X ∧ y.1 ∈ X ∧ G.Adj x.1 y.1)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | single hab =>
    intro hb
    exact Relation.TransGen.single ⟨hab.1, hab.2.1, hab.2.2⟩
  | @tail y z hy hyz ih =>
    intro hz
    have hyS : y ∈ S := reach_closed G S hclosed hy ha
    exact Relation.TransGen.tail (ih hyS) ⟨hyz.1, hyz.2.1, hyz.2.2⟩

private lemma transGen_in_compl {V : Type} (G : Digraph V) (S : Set V)
    (hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S) {X : Set V}
    {a b : V} (ha : a ∉ S) (hb : b ∉ S)
    (h : Relation.TransGen (fun x y => x ∈ X ∧ y ∈ X ∧ G.Adj x y) a b) :
    Relation.TransGen
      (fun x y : ↥Sᶜ => x.1 ∈ X ∧ y.1 ∈ X ∧ G.Adj x.1 y.1)
      ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | single hab =>
    exact Relation.TransGen.single ⟨hab.1, hab.2.1, hab.2.2⟩
  | @tail y z _ hyz ih =>
    have hyS : y ∉ S := fun hyin => hb (hclosed y z hyin hyz.2.2)
    exact Relation.TransGen.tail (ih hyS) ⟨hyz.1, hyz.2.1, hyz.2.2⟩

theorem h3_proof : OMA.R_opg_partitioning_planar_digraphs_R1.H3 := by
  classical
  intro V _ G hnot hsub
  push Not at hnot
  obtain ⟨u, v, huv⟩ := hnot
  let S : Set V := {x | Relation.ReflTransGen G.Adj u x}
  have huS : u ∈ S := Relation.ReflTransGen.refl
  have hvS : v ∉ S := huv
  have hS_ne : S ≠ Set.univ := fun h => hvS (h ▸ Set.mem_univ v)
  have hSc_ne : Sᶜ ≠ Set.univ := fun h =>
    (show u ∉ Sᶜ from not_not.mpr huS) (h ▸ Set.mem_univ u)
  obtain ⟨c1, hc1⟩ := hsub S hS_ne
  obtain ⟨c2, hc2⟩ := hsub Sᶜ hSc_ne
  let c : V → Fin 2 := fun x => if hx : x ∈ S then c1 ⟨x, hx⟩ else c2 ⟨x, hx⟩
  have hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S :=
    fun a b ha hab => Relation.ReflTransGen.tail ha hab
  refine ⟨c, fun i w hw hcyc => ?_⟩
  by_cases hwS : w ∈ S
  · have h1 := transGen_in_closed G S hclosed hwS hcyc hwS
    have hc1w : c1 ⟨w, hwS⟩ = i := by simpa [c, hwS] using hw
    refine hc1 i ⟨w, hwS⟩ hc1w ?_
    exact transGen_mono (fun x y ⟨hx, hy, hadj⟩ => ⟨by simpa [c, x.2] using hx, by simpa [c, y.2] using hy, hadj⟩) h1
  · have h2 := transGen_in_compl G S hclosed hwS hwS hcyc
    have hc2w : c2 ⟨w, hwS⟩ = i := by simpa [c, hwS] using hw
    refine hc2 i ⟨w, hwS⟩ hc2w ?_
    exact transGen_mono (fun x y ⟨hx, hy, hadj⟩ => ⟨by simpa [c, show x.1 ∉ S from x.2] using hx, by simpa [c, show y.1 ∉ S from y.2] using hy, hadj⟩) h2

end OMA.P_opg_partitioning_planar_digraphs_R1_H3

theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1.H3 :=
  OMA.P_opg_partitioning_planar_digraphs_R1_H3.h3_proof
