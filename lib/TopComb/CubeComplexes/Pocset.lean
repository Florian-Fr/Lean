module

public import TopComb.CubeComplexes.InconsistentPairs
public import Mathlib.Order.Zorn

/-!
# Pocsets and their dual median graphs

A *pocset* is a poset with an order-reversing involution `a ↦ a*` such that `a` and `a*` are never
comparable. The halfspaces of a median graph, without the empty set and the set of all vertices,
form a pocset with `H* = Hᶜ`. An *ultrafilter* on a pocset is an upper set that contains exactly one
of `a` and `a*` for every `a`. Two ultrafilters are adjacent if they differ in exactly one pair
`a, a*`.

* `TopComb.CubeComplexes.exists_pocsetUltrafilter`: two elements `a, b` lie in a common ultrafilter
  if and only if `¬ a ≤ b*`.
* `TopComb.CubeComplexes.isMedianGraph_dualGraph`: **the ultrafilters that differ from a given one
  in finitely many elements form a median graph.**
* `TopComb.CubeComplexes.halfspaceDualIso`: **every median graph is the dual graph of its pocset of
  halfspaces.**
* `TopComb.CubeComplexes.pocsetDualEquiv`: **every finite pocset is the pocset of halfspaces of its
  dual graph.**

The definition of a pocset follows Roller, without the least and the greatest element.

## References

* M. Roller, *Poc sets, median algebras and group actions*, arXiv:1607.07747.
* M. Sageev, *Ends of group pairs and non-positively curved cube complexes*, Proc. London Math.
  Soc. 71 (1995).
-/

@[expose] public section

open Set

namespace TopComb.CubeComplexes

/-- A pocset: a poset with an order-reversing involution such that no element is comparable to its
image. -/
class Pocset (P : Type*) extends PartialOrder P where
  /-- The involution. -/
  opp : P → P
  /-- It is an involution. -/
  opp_opp : ∀ a, opp (opp a) = a
  /-- It reverses the order. -/
  opp_le_opp : ∀ {a b}, a ≤ b → opp b ≤ opp a
  /-- No element is below its image. -/
  not_le_opp : ∀ a, ¬ a ≤ opp a

export Pocset (opp opp_opp opp_le_opp not_le_opp)

section Pocset

variable {P : Type*} [Pocset P] {a b : P}

theorem not_opp_le (a : P) : ¬ opp a ≤ a := by
  have := not_le_opp (opp a); rwa [opp_opp] at this

theorem opp_ne (a : P) : opp a ≠ a := fun h => not_opp_le a h.le

theorem le_opp_comm : a ≤ opp b ↔ b ≤ opp a :=
  ⟨fun h => by simpa only [opp_opp] using opp_le_opp h,
    fun h => by simpa only [opp_opp] using opp_le_opp h⟩

theorem opp_injective : Function.Injective (opp : P → P) :=
  Function.LeftInverse.injective (g := opp) opp_opp

/-! ### Ultrafilters -/

/-- An ultrafilter on a pocset: an upper set that contains exactly one of `a` and `a*`. -/
@[ext] structure PocsetUltrafilter (P : Type*) [Pocset P] where
  /-- The elements of the ultrafilter. -/
  carrier : Set P
  /-- An ultrafilter is an upper set. -/
  mem_of_le : ∀ {a b}, a ≤ b → a ∈ carrier → b ∈ carrier
  /-- It contains exactly one of `a` and `a*`. -/
  opp_mem_iff : ∀ {a}, opp a ∈ carrier ↔ a ∉ carrier

namespace PocsetUltrafilter

instance : Membership P (PocsetUltrafilter P) := ⟨fun U a => a ∈ U.carrier⟩

theorem mem_carrier {U : PocsetUltrafilter P} : a ∈ U.carrier ↔ a ∈ U := Iff.rfl

theorem mem_mono {U : PocsetUltrafilter P} (h : a ≤ b) (ha : a ∈ U) : b ∈ U := U.mem_of_le h ha

theorem opp_mem {U : PocsetUltrafilter P} : opp a ∈ U ↔ a ∉ U := U.opp_mem_iff

theorem ext_mem {U V : PocsetUltrafilter P} (h : ∀ a, a ∈ U ↔ a ∈ V) : U = V :=
  PocsetUltrafilter.ext (Set.ext h)

theorem eq_of_subset {U V : PocsetUltrafilter P} (h : ∀ a ∈ U, a ∈ V) : U = V :=
  ext_mem fun a => ⟨h a, fun ha => by_contra fun ha' => opp_mem.1 (h _ (opp_mem.2 ha')) ha⟩

/-- The majority of three ultrafilters is an ultrafilter. -/
def majority (U V W : PocsetUltrafilter P) : PocsetUltrafilter P where
  carrier := {a | a ∈ U ∧ a ∈ V ∨ a ∈ V ∧ a ∈ W ∨ a ∈ U ∧ a ∈ W}
  mem_of_le h := by
    have h₁ := mem_mono (U := U) h
    have h₂ := mem_mono (U := V) h
    have h₃ := mem_mono (U := W) h
    simp only [mem_ofPred_eq]; tauto
  opp_mem_iff := by
    intro a; simp only [mem_ofPred_eq, opp_mem]; tauto

/-- Exchange a minimal element `a` of an ultrafilter with `a*`. -/
def exchange (U : PocsetUltrafilter P) (a : P) (ha : a ∈ U) (hmin : ∀ b ∈ U, b ≤ a → b = a) :
    PocsetUltrafilter P where
  carrier := {b | b ∈ U ∧ b ≠ a ∨ b = opp a}
  mem_of_le := by
    rintro b c hbc (⟨hb, hne⟩ | rfl)
    · refine Or.inl ⟨mem_mono hbc hb, ?_⟩
      rintro rfl
      exact hne (hmin b hb hbc)
    · by_cases hc : c ∈ U
      · exact Or.inl ⟨hc, fun h => not_opp_le a (h ▸ hbc)⟩
      · refine Or.inr ?_
        have h₁ : opp c ≤ a := by simpa only [opp_opp] using opp_le_opp hbc
        rw [← hmin _ (opp_mem.2 hc) h₁, opp_opp]
  opp_mem_iff := by
    intro b
    simp only [mem_ofPred_eq, opp_mem, opp_injective.eq_iff]
    rcases eq_or_ne b a with rfl | hb
    · simp [(opp_ne b).symm]
    rcases eq_or_ne b (opp a) with rfl | hb'
    · simp [opp_opp, opp_mem, ha, hb]
    · have : opp b ≠ a := fun h => hb' (by rw [← h, opp_opp])
      simp [hb, hb', this]

theorem mem_exchange {U : PocsetUltrafilter P} {ha : a ∈ U} {hmin : ∀ b ∈ U, b ≤ a → b = a} :
    b ∈ U.exchange a ha hmin ↔ b ∈ U ∧ b ≠ a ∨ b = opp a := Iff.rfl

end PocsetUltrafilter

end Pocset

open PocsetUltrafilter

section Pocset

variable {P : Type*} [Pocset P] {a b : P}

/-- **Existence of ultrafilters.** Two elements `a, b` of a pocset lie in a common ultrafilter if
and only if `a` is not below `b*`. -/
theorem exists_pocsetUltrafilter : (∃ U : PocsetUltrafilter P, a ∈ U ∧ b ∈ U) ↔ ¬ a ≤ opp b := by
  refine ⟨fun ⟨U, ha, hb⟩ h => opp_mem.1 (mem_mono h ha) hb, fun hab => ?_⟩
  -- the upper sets that do not contain an element together with its image
  let F : Set (Set P) := {S | IsUpperSet S ∧ ∀ c ∈ S, opp c ∉ S}
  have h₀ : Ici a ∪ Ici b ∈ F := by
    refine ⟨(IsUpperSet.Ici a).union (IsUpperSet.Ici b), ?_⟩
    rintro c (hc | hc) (hc' | hc')
    · exact not_le_opp a (hc.trans (le_opp_comm.1 hc'))
    · exact hab (hc.trans (le_opp_comm.1 hc'))
    · exact hab (le_opp_comm.1 (hc.trans (le_opp_comm.1 hc')))
    · exact not_le_opp b (hc.trans (le_opp_comm.1 hc'))
  obtain ⟨S, hS₀, hS⟩ := zorn_subset_nonempty F (fun c hcF hc hne => by
    refine ⟨⋃₀ c, ⟨isUpperSet_sUnion fun S hS => (hcF hS).1, ?_⟩,
      fun S hS => subset_sUnion_of_mem hS⟩
    rintro x ⟨S, hS, hx⟩ ⟨T, hT, hx'⟩
    rcases hc.total hS hT with h | h
    · exact (hcF hT).2 x (h hx) hx'
    · exact (hcF hS).2 x hx (h hx')) _ h₀
  refine ⟨⟨S, fun h => hS.prop.1 h, fun {c} => ⟨fun h h' => hS.prop.2 c h' h, fun hc => ?_⟩⟩,
    hS₀ (Or.inl le_rfl), hS₀ (Or.inr le_rfl)⟩
  by_contra hc'
  refine hc (hS.le_of_ge (y := S ∪ Ici c) ⟨hS.prop.1.union (IsUpperSet.Ici c), ?_⟩
    subset_union_left (Or.inr le_rfl))
  rintro x (hx | hx) (hx' | hx')
  · exact hS.prop.2 x hx hx'
  · exact hc' (hS.prop.1 (le_opp_comm.1 hx') hx)
  · exact hc' (hS.prop.1 (opp_le_opp hx) hx')
  · exact not_le_opp c (hx.trans (le_opp_comm.1 hx'))

instance : Nonempty (PocsetUltrafilter P) := by
  by_cases h : Nonempty P
  · obtain ⟨a⟩ := h
    exact ⟨(exists_pocsetUltrafilter.2 (not_le_opp a)).choose⟩
  · exact ⟨⟨∅, fun {a} => (h ⟨a⟩).elim, fun {a} => (h ⟨a⟩).elim⟩⟩

/-! ### The dual graph -/

instance (U₀ : PocsetUltrafilter P) :
    Nonempty {U : PocsetUltrafilter P // (U.carrier \ U₀.carrier).Finite} := ⟨⟨U₀, by simp⟩⟩

/-- The ultrafilters that contain only finitely many elements outside of `U₀`. -/
abbrev DualVertex (U₀ : PocsetUltrafilter P) : Type _ :=
  {U : PocsetUltrafilter P // (U.carrier \ U₀.carrier).Finite}

/-- **The dual graph** of a pocset at an ultrafilter `U₀`: the vertices are the ultrafilters that
differ from `U₀` in finitely many elements, and two of them are adjacent if there is exactly one
element that lies in the first and not in the second. -/
def dualGraph (U₀ : PocsetUltrafilter P) : SimpleGraph (DualVertex U₀) where
  Adj U V := ∃! a, a ∈ U.1 ∧ a ∉ V.1
  symm := ⟨by
    rintro U V ⟨a, ⟨h₁, h₂⟩, h⟩
    refine ⟨opp a, ⟨opp_mem.2 h₂, fun h => opp_mem.1 h h₁⟩, fun b hb => ?_⟩
    rw [← h (opp b) ⟨opp_mem.2 hb.2, fun h => opp_mem.1 h hb.1⟩, opp_opp]⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => h.2 h.1⟩

variable {U₀ : PocsetUltrafilter P}

theorem dualGraph_adj {U V : DualVertex U₀} :
    (dualGraph U₀).Adj U V ↔ ∃! a, a ∈ U.1 ∧ a ∉ V.1 := Iff.rfl

namespace DualVertex

/-- The elements of an ultrafilter that do not lie in `U₀`. -/
noncomputable def outside (U : DualVertex U₀) : Finset P := U.2.toFinset

theorem mem_outside {U : DualVertex U₀} : a ∈ outside U ↔ a ∈ U.1 ∧ a ∉ U₀ := by
  simp [outside, mem_carrier]

open scoped symmDiff
open Finset (card_le_one card_lt_card)

variable [DecidableEq P]

theorem mem_symmDiff_outside {U V : DualVertex U₀} :
    a ∈ outside U ∆ outside V ↔ a ∉ U₀ ∧ ¬ (a ∈ U.1 ↔ a ∈ V.1) := by
  rw [Finset.mem_symmDiff, mem_outside, mem_outside]; tauto

theorem card_outside_le_one (U V : DualVertex U₀) (h : (dualGraph U₀).Adj U V) :
    (outside U ∆ outside V).card ≤ 1 := by
  obtain ⟨a, -, h⟩ := h
  have key {b : P} (hb : b ∈ outside U ∆ outside V) : b = a ∨ opp b = a := by
    rw [mem_symmDiff_outside] at hb
    by_cases hbU : b ∈ U.1
    · exact Or.inl (h b ⟨hbU, by tauto⟩)
    · exact Or.inr (h _ ⟨opp_mem.2 hbU, fun h => opp_mem.1 h (by tauto)⟩)
  refine card_le_one.2 fun b hb c hc => ?_
  have hb' := (mem_symmDiff_outside.1 hb).1
  have hc' := (mem_symmDiff_outside.1 hc).1
  rcases key hb with h₁ | h₁ <;> rcases key hc with h₂ | h₂
  · rw [h₁, h₂]
  · exact absurd (opp_mem.2 hc') (by rwa [h₂, ← h₁])
  · exact absurd (opp_mem.2 hb') (by rwa [h₁, ← h₂])
  · exact opp_injective (h₁.trans h₂.symm)

theorem finite_sdiff (U V : DualVertex U₀) : {a | a ∈ U.1 ∧ a ∉ V.1}.Finite := by
  refine ((outside U ∆ outside V).finite_toSet.union
    ((outside U ∆ outside V).finite_toSet.preimage opp_injective.injOn)).subset fun a ha => ?_
  by_cases h : a ∈ U₀
  · refine Or.inr (mem_symmDiff_outside.2 ⟨fun h' => opp_mem.1 h' h, ?_⟩)
    rw [opp_mem, opp_mem]; exact fun h => (h.2 ha.2) ha.1
  · exact Or.inl (mem_symmDiff_outside.2 ⟨h, fun h => ha.2 (h.1 ha.1)⟩)

theorem exists_adj_card_outside_lt (U V : DualVertex U₀) (h : U ≠ V) :
    ∃ U', (dualGraph U₀).Adj U U' ∧
      (outside U' ∆ outside V).card < (outside U ∆ outside V).card := by
  have hne : {a | a ∈ U.1 ∧ a ∉ V.1}.Nonempty := by
    by_contra hne
    refine h (Subtype.ext (eq_of_subset fun a ha => by_contra fun ha' => hne ⟨a, ha, ha'⟩))
  obtain ⟨a, ha⟩ := (finite_sdiff U V).exists_minimal hne
  have hmin (b : P) (hb : b ∈ U.1) (hba : b ≤ a) : b = a :=
    hba.antisymm (ha.le_of_le ⟨hb, fun hbV => ha.prop.2 (mem_mono hba hbV)⟩ hba)
  have hfin : ((U.1.exchange a ha.prop.1 hmin).carrier \ U₀.carrier).Finite := by
    refine (U.2.union (finite_singleton (opp a))).subset ?_
    rintro b ⟨hb | hb, hb'⟩
    exacts [Or.inl ⟨hb.1, hb'⟩, Or.inr hb]
  have hsub (b : P) : b ∈ outside (⟨_, hfin⟩ : DualVertex U₀) ∆ outside V ↔
      b ∈ outside U ∆ outside V ∧ b ≠ a ∧ b ≠ opp a := by
    rw [mem_symmDiff_outside, mem_symmDiff_outside, mem_exchange]
    have h₁ := ha.prop.1
    have h₂ := ha.prop.2
    have h₃ := opp_mem.2 h₂
    have h₄ := (opp_ne a).symm
    rcases eq_or_ne b a with rfl | hb
    · simp [h₂, h₄]
    rcases eq_or_ne b (opp a) with rfl | hb'
    · simp [h₃]
    · simp [hb, hb']
  refine ⟨⟨_, hfin⟩, ⟨a, ⟨ha.prop.1, ?_⟩, ?_⟩, card_lt_card ⟨fun b hb => ((hsub b).1 hb).1, ?_⟩⟩
  · rw [mem_exchange]
    rintro (h | h)
    exacts [h.2 rfl, opp_ne a h.symm]
  · rintro b ⟨hb, hb'⟩
    rw [mem_exchange] at hb'
    by_contra hba
    exact hb' (Or.inl ⟨hb, hba⟩)
  · intro hs
    by_cases haU : a ∈ U₀
    · have := hs (mem_symmDiff_outside.2 ⟨fun h => opp_mem.1 h haU, by
        rw [opp_mem, opp_mem]; exact fun h => (h.2 ha.prop.2) ha.prop.1⟩)
      exact ((hsub _).1 this).2.2 rfl
    · have := hs (mem_symmDiff_outside.2 ⟨haU, fun h => ha.prop.2 (h.1 ha.prop.1)⟩)
      exact ((hsub _).1 this).2.1 rfl

end DualVertex

open DualVertex

variable (U₀) in
/-- **The dual graph of a pocset is a median graph.** The median of three ultrafilters is their
majority. -/
theorem isMedianGraph_dualGraph : IsMedianGraph (dualGraph U₀) := by
  classical
  refine isMedianGraph_of_finset outside card_outside_le_one exists_adj_card_outside_lt
    fun U V W => ⟨⟨U.1.majority V.1 W.1, (U.2.union V.2).subset ?_⟩, Finset.ext fun a => ?_⟩
  · rintro a ⟨h | h | h, ha⟩
    exacts [Or.inl ⟨h.1, ha⟩, Or.inr ⟨h.1, ha⟩, Or.inl ⟨h.1, ha⟩]
  · simp only [Finset.mem_union, Finset.mem_inter, mem_outside]
    change (a ∈ U.1 ∧ a ∈ V.1 ∨ a ∈ V.1 ∧ a ∈ W.1 ∨ a ∈ U.1 ∧ a ∈ W.1) ∧ a ∉ U₀ ↔ _
    tauto

/-- The ultrafilters that contain `a` form a halfspace of the dual graph. -/
theorem isHalfspace_mem (a : P) :
    IsHalfspace (dualGraph U₀) {U : DualVertex U₀ | a ∈ U.1} := by
  classical
  have key {a : P} (ha : a ∉ U₀) : IsHalfspace (dualGraph U₀) {U : DualVertex U₀ | a ∈ U.1} := by
    constructor <;> intro S hS T hT U hU <;>
      rw [mem_geodInterval_iff_of_finset outside card_outside_le_one
        exists_adj_card_outside_lt] at hU
    · exact (mem_outside.1 (hU.1 (Finset.mem_inter.2
        ⟨mem_outside.2 ⟨hS, ha⟩, mem_outside.2 ⟨hT, ha⟩⟩))).1
    · intro hp
      rcases Finset.mem_union.1 (hU.2 (mem_outside.2 ⟨hp, ha⟩)) with h | h
      exacts [hS (mem_outside.1 h).1, hT (mem_outside.1 h).1]
  by_cases ha : a ∈ U₀
  · have h := (key (a := opp a) fun h => opp_mem.1 h ha).compl
    convert h using 1
    ext U
    simp [opp_mem]
  · exact key ha

/-- An edge of the dual graph from an ultrafilter that contains `a` to one that does not contain
`a` differs in `a`, and the halfspace of the edge is the set of ultrafilters that contain `a`. -/
theorem side_dualGraph {U V : DualVertex U₀} (h : (dualGraph U₀).Adj U V) (hU : a ∈ U.1)
    (hV : a ∉ V.1) : side (dualGraph U₀) U V = {W : DualVertex U₀ | a ∈ W.1} :=
  ((isMedianGraph_dualGraph U₀).eq_side (isHalfspace_mem a) h hU hV).symm

end Pocset

/-! ### The pocset of halfspaces -/

section Halfspaces

variable {V : Type*} {G : SimpleGraph V}

/-- The halfspaces of a graph that are nonempty and have a nonempty complement. -/
def ProperHalfspace (G : SimpleGraph V) : Type _ :=
  {H : Set V // IsHalfspace G H ∧ H.Nonempty ∧ Hᶜ.Nonempty}

/-- The proper halfspaces form a pocset with the complement as involution. -/
instance : Pocset (ProperHalfspace G) where
  le H K := H.1 ⊆ K.1
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (h₁.antisymm h₂)
  opp H := ⟨H.1ᶜ, H.2.1.compl, H.2.2.2, by rw [compl_compl]; exact H.2.2.1⟩
  opp_opp H := Subtype.ext (compl_compl H.1)
  opp_le_opp h := compl_subset_compl.2 h
  not_le_opp H h := by
    obtain ⟨x, hx⟩ := H.2.2.1
    exact h hx hx

theorem ProperHalfspace.le_def {H K : ProperHalfspace G} : H ≤ K ↔ H.1 ⊆ K.1 := Iff.rfl

theorem ProperHalfspace.mem_opp {H : ProperHalfspace G} {x : V} : x ∈ (opp H).1 ↔ x ∉ H.1 := Iff.rfl

/-- The ultrafilter of the halfspaces that contain the vertex `x`. -/
def vertexUltrafilter (G : SimpleGraph V) (x : V) : PocsetUltrafilter (ProperHalfspace G) where
  carrier := {H | x ∈ H.1}
  mem_of_le h hx := h hx
  opp_mem_iff := Iff.rfl

theorem mem_vertexUltrafilter {x : V} {H : ProperHalfspace G} :
    H ∈ vertexUltrafilter G x ↔ x ∈ H.1 := Iff.rfl

variable (h : IsMedianGraph G) (v : V)
include h

/-- The vertex of the dual graph given by a vertex of a median graph. -/
def dualVertex (x : V) : DualVertex (vertexUltrafilter G v) :=
  ⟨vertexUltrafilter G x, Set.Finite.of_finite_image ((h.finite_separating x v).subset (by
    rintro _ ⟨H, hH, rfl⟩; exact ⟨H.2.1, hH.1, hH.2⟩)) Subtype.val_injective.injOn⟩

theorem dualVertex_bijective : Function.Bijective (dualVertex h v) := by
  constructor
  · intro x y hxy
    refine h.eq_of_forall_mem_iff fun H hH => ?_
    rcases H.eq_empty_or_nonempty with rfl | hne
    · simp
    rcases Hᶜ.eq_empty_or_nonempty with h' | hne'
    · rw [compl_empty_iff.1 h']; simp
    have h₁ : vertexUltrafilter G x = vertexUltrafilter G y := congrArg Subtype.val hxy
    have h₂ : (⟨H, hH, hne, hne'⟩ : ProperHalfspace G) ∈ vertexUltrafilter G x ↔
        (⟨H, hH, hne, hne'⟩ : ProperHalfspace G) ∈ vertexUltrafilter G y := by rw [h₁]
    exact h₂
  · intro U
    -- the halfspaces in `U` that do not contain `v` form a consistent ideal
    let e (H : RootedHalfspace G v) : ProperHalfspace G := ⟨H.1, H.2.1, H.2.2.1, ⟨v, H.2.2.2⟩⟩
    have he : Function.Injective e := fun H K hHK =>
      Subtype.ext (congrArg (fun H : ProperHalfspace G => H.1) hHK)
    have hfin : (e ⁻¹' (U.1.carrier \ (vertexUltrafilter G v).carrier)).Finite :=
      U.2.preimage he.injOn
    let S : ConsistentIdeal (RootedHalfspace G v) :=
      { elems := hfin.toFinset
        mem_of_le := fun H K hHK hK => by
          rw [Finite.mem_toFinset] at *
          exact ⟨U.1.mem_of_le (show e K ≤ e H from hHK) hK.1, H.2.2.2⟩
        consistent := fun H hH K hK hd => by
          rw [Finite.mem_toFinset] at *
          exact opp_mem.1 (mem_mono (U := U.1) (show e H ≤ opp (e K) from
            disjoint_left.1 hd) hH.1) hK.1 }
    obtain ⟨x, hx⟩ := rootedIdeal_surjective h S
    have key (H : RootedHalfspace G v) : x ∈ H.1 ↔ e H ∈ U.1 := by
      rw [← mem_rootedIdeal h, hx, Finite.mem_toFinset]
      exact ⟨fun h => h.1, fun h => ⟨h, H.2.2.2⟩⟩
    refine ⟨x, Subtype.ext (ext_mem fun H => ?_)⟩
    change x ∈ H.1 ↔ _
    by_cases hv : v ∈ H.1
    · rw [← not_iff_not, ← opp_mem]
      exact key ⟨H.1ᶜ, H.2.1.compl, H.2.2.2, fun h => h hv⟩
    · exact key ⟨H.1, H.2.1, H.2.2.1, hv⟩

/-- **Every median graph is the dual graph of its pocset of halfspaces.** A vertex corresponds to
the ultrafilter of the halfspaces that contain it. -/
noncomputable def halfspaceDualIso : G ≃g dualGraph (vertexUltrafilter G v) where
  toEquiv := Equiv.ofBijective _ (dualVertex_bijective h v)
  map_rel_iff' := by
    intro x y
    change (∃! H : ProperHalfspace G, x ∈ H.1 ∧ y ∉ H.1) ↔ _
    constructor
    · rintro ⟨H, hH, hun⟩
      have : IsMedianGraph.separating G x y = {H.1} := by
        ext K
        refine ⟨fun hK => ?_, ?_⟩
        · exact congrArg (fun H : ProperHalfspace G => H.1)
            (hun ⟨K, hK.1, ⟨x, hK.2.1⟩, ⟨y, hK.2.2⟩⟩ hK.2)
        · rintro rfl; exact ⟨H.2.1, hH⟩
      rw [← SimpleGraph.dist_eq_one_iff_adj, ← h.ncard_separating, this, ncard_singleton]
    · intro hxy
      refine ⟨⟨side G x y, h.isHalfspace_side hxy, ⟨x, IsMedianGraph.left_mem_side hxy⟩,
        ⟨y, IsMedianGraph.right_notMem_side x y⟩⟩, ⟨IsMedianGraph.left_mem_side hxy,
        IsMedianGraph.right_notMem_side x y⟩, fun H hH => Subtype.ext ?_⟩
      exact h.eq_side H.2.1 hxy hH.1 hH.2

theorem halfspaceDualIso_apply (x : V) : (halfspaceDualIso h v x).1 = vertexUltrafilter G x := rfl

end Halfspaces

/-! ### Finite pocsets -/

section Finite

variable {P : Type*} [Pocset P] [Finite P] (U₀ : PocsetUltrafilter P)

/-- The halfspace of an element `a` of a finite pocset: the ultrafilters that contain `a`. -/
def elementHalfspace (a : P) : ProperHalfspace (dualGraph U₀) :=
  ⟨{U | a ∈ U.1}, isHalfspace_mem a, by
    obtain ⟨U, hU, -⟩ := exists_pocsetUltrafilter.2 (not_le_opp a)
    exact ⟨⟨U, toFinite _⟩, hU⟩, by
    obtain ⟨U, hU, -⟩ := exists_pocsetUltrafilter.2 (not_le_opp (opp a))
    exact ⟨⟨U, toFinite _⟩, opp_mem.1 hU⟩⟩

theorem elementHalfspace_le_iff {a b : P} :
    elementHalfspace U₀ a ≤ elementHalfspace U₀ b ↔ a ≤ b := by
  refine ⟨fun h => by_contra fun hab => ?_, fun h U hU => mem_mono h hU⟩
  obtain ⟨U, ha, hb⟩ := exists_pocsetUltrafilter.2
    (show ¬ a ≤ opp (opp b) by rwa [opp_opp])
  exact opp_mem.1 hb (h (show (⟨U, toFinite _⟩ : DualVertex U₀) ∈ _ from ha))

theorem elementHalfspace_opp (a : P) :
    elementHalfspace U₀ (opp a) = opp (elementHalfspace U₀ a) :=
  Subtype.ext (Set.ext fun _ => opp_mem)

theorem elementHalfspace_surjective : Function.Surjective (elementHalfspace U₀) := by
  intro H
  have hG := isMedianGraph_dualGraph U₀
  obtain ⟨U, hU⟩ := H.2.2.1
  obtain ⟨V, hV⟩ := H.2.2.2
  obtain ⟨p⟩ := hG.connected.preconnected U V
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart H.1 hU hV
  obtain ⟨a, ⟨ha₁, ha₂⟩, -⟩ := d.adj
  refine ⟨a, Subtype.ext ?_⟩
  exact (side_dualGraph d.adj ha₁ ha₂).symm.trans (hG.eq_side H.2.1 d.adj hd₁ hd₂).symm

/-- **Every finite pocset is the pocset of halfspaces of its dual graph.** The isomorphism respects
the involutions by `elementHalfspace_opp`. -/
noncomputable def pocsetDualEquiv : P ≃o ProperHalfspace (dualGraph U₀) where
  toEquiv := Equiv.ofBijective (elementHalfspace U₀)
    ⟨fun _ _ h => le_antisymm ((elementHalfspace_le_iff U₀).1 h.le)
      ((elementHalfspace_le_iff U₀).1 h.ge), elementHalfspace_surjective U₀⟩
  map_rel_iff' := elementHalfspace_le_iff U₀

theorem pocsetDualEquiv_opp (a : P) :
    pocsetDualEquiv U₀ (opp a) = opp (pocsetDualEquiv U₀ a) := elementHalfspace_opp U₀ a

end Finite

end TopComb.CubeComplexes
