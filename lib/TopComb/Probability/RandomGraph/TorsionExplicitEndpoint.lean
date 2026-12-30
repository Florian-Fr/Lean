module

public import TopComb.Probability.RandomGraph.TorsionPentagonSigns
public import TopComb.Probability.RandomGraph.TorsionPatternRank
public import TopComb.Simplicial.OrientedChains
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Torsion of order two from an isolated pentagon with a filling modulo two

Let `X` be a family of triangles on a finite linearly ordered vertex set, and let `lmFaceFamily 2 X`
be the complex with all sets of at most two vertices and the triangles of `X`. Let the five
triangles `{v i, v (i+1), v (i+2)}` (`i` modulo `5`) of a pentagon belong to `X`, and let every
other triangle of `X` contain none of the five edges `{v i, v (i+1)}`. Modulo two, the boundary of
the sum of the five triangles is the sum of the five diagonals `{v i, v (i+2)}`
(`pentagonResidual_eq`).

* `redHom_two_torsion_of_even_boundary`: an integral chain whose boundary is `2 b`, where `b` is not
  a boundary, gives a nonzero class of order two in reduced simplicial homology;
* `pentagon_kernel_zero_chain`: every integral cycle supported on the pentagon and on triangles
  avoiding its edges vanishes on the triangles of the pentagon;
* `torsion_of_pentagon_modTwo_fill`: if the residual is, modulo two, the boundary of a chain of
  triangles of `X` that contain no edge of the pentagon, then `H̃_1` of the complex with integral
  coefficients has an element of order two.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.RandomGraph

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The sets with at most `d` elements and the subsets of members of `X`. -/
def lmFaceFamily (d : ℕ) (X : Finset (Finset V)) : Set (Finset V) :=
  {s | s.card ≤ d ∨ ∃ θ ∈ X, s ⊆ θ}

omit [LinearOrder V] [Fintype V] in
/-- The family `lmFaceFamily d X` is closed under subsets. -/
theorem lmFaceFamily_lower (d : ℕ) (X : Finset (Finset V)) :
    ∀ s ∈ lmFaceFamily d X, ∀ t ⊆ s, t ∈ lmFaceFamily d X := by
  intro s hs t ht
  rcases hs with hs | ⟨θ,hθ,hsub⟩
  · exact Or.inl ((Finset.card_le_card ht).trans hs)
  · exact Or.inr ⟨θ,hθ,ht.trans hsub⟩

omit [Fintype V] in
/-- The sets with `d + 1` elements of `lmFaceFamily d X` are the members of `X`. -/
theorem mem_lmFaceFamily_top (d : ℕ) (X : Finset (Finset V))
    (hX : ∀ θ ∈ X, θ.card = d+1) {s : Finset V} (hs : s.card=d+1) :
    s ∈ lmFaceFamily d X ↔ s ∈ X := by
  constructor
  · rintro (h | ⟨θ,hθ,hsub⟩)
    · omega
    · have he : s=θ := Finset.eq_of_subset_of_card_le hsub (by rw [hs,hX θ hθ])
      exact he ▸ hθ
  · exact fun h => Or.inr ⟨s,h,Finset.Subset.rfl⟩

/-- Reduction modulo two of integral chains. -/
def modTwoChain : (Finset V →₀ ℤ) →+ (Finset V →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (Int.castRingHom (ZMod 2)).toAddMonoidHom

omit [LinearOrder V] [Fintype V] in
@[simp] theorem modTwoChain_apply (c : Finset V →₀ ℤ) (s : Finset V) :
    modTwoChain c s = (c s : ZMod 2) := rfl

omit [Fintype V] in
/-- Reduction modulo two commutes with the boundary of a face. -/
lemma modTwoChain_bdFace (s : Finset V) :
    modTwoChain (bdFace ℤ s) = bdFace (ZMod 2) s := by
  ext t
  simp only [modTwoChain_apply, bdFace_apply, Int.cast_sum, Int.cast_ite, Int.cast_zero]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [sgn]

omit [Fintype V] in
/-- Reduction modulo two commutes with the boundary. -/
lemma modTwoChain_bd (c : Finset V →₀ ℤ) :
    modTwoChain (bd ℤ c) = bd (ZMod 2) (modTwoChain c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb, map_add]
  | single s a =>
    rw [bd_single]
    have hs : modTwoChain (Finsupp.single s a) = Finsupp.single s (a : ZMod 2) := by
      ext u
      by_cases h : s = u <;> simp [h]
    rw [map_zsmul, modTwoChain_bdFace, hs, bd_single]
    ext u
    simp [Finsupp.smul_apply, zsmul_eq_mul, smul_eq_mul]

/-- Lift a mod-two chain canonically by its coefficients 0 and 1. -/
def integralLift (c : Finset V →₀ ZMod 2) : Finset V →₀ ℤ :=
  Finsupp.mapRange (fun a => (a.val : ℤ)) (by simp) c

omit [LinearOrder V] [Fintype V] in
/-- The lift reduces to the given chain. -/
lemma modTwoChain_integralLift (c : Finset V →₀ ZMod 2) :
    modTwoChain (integralLift c) = c := by
  ext s
  simp [integralLift, Finsupp.mapRange_apply]

omit [LinearOrder V] [Fintype V] in
/-- The support of the lift is contained in the support of the chain. -/
lemma integralLift_support (c : Finset V →₀ ZMod 2) :
    (integralLift c).support ⊆ c.support := Finsupp.support_mapRange

omit [LinearOrder V] [Fintype V] in
/-- If coefficient reduction vanishes, the chain is twice an integral chain. -/
lemma exists_half_chain (x : Finset V →₀ ℤ) (hx : modTwoChain x = 0) :
    ∃ y : Finset V →₀ ℤ, (2 : ℤ) • y = x := by
  let y := Finsupp.mapRange (fun a : ℤ => a / 2) (by decide) x
  refine ⟨y, ?_⟩
  ext s
  have hs : (x s : ZMod 2) = 0 := by
    have hh := congrArg (fun z : Finset V →₀ ZMod 2 => z s) hx
    simpa using hh
  have he := ZMod.val_intCast (n:=2) (x s)
  rw [hs,ZMod.val_zero] at he
  change 2 * (x s / 2) = x s
  omega

omit [Fintype V] in
/-- Reduced homology contains a nonzero class killed by two if an even boundary `2 b` has a half
`b` that is not an integral boundary. -/
theorem redHom_two_torsion_of_even_boundary {S : Set (Finset V)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (n : ℕ)
    (z b : Finset V →₀ ℤ) (hz : supp ℤ S (n+2) z)
    (hb : bd ℤ z = (2 : ℤ) • b)
    (hn : ∀ w : Finset V →₀ ℤ, supp ℤ S (n+2) w → bd ℤ w ≠ b) :
    ∃ u : RedHom ℤ S n, u ≠ 0 ∧ (2 : ℤ) • u = 0 := by
  have hsup : supp ℤ S (n+1) b := by
    have hh : supp ℤ S (n+1) (bd ℤ z) := supp_bd ℤ hS hz
    rw [supp_iff] at hh ⊢
    intro s hs
    apply hh s
    rw [hb,Finsupp.smul_apply,smul_eq_mul]
    exact mul_ne_zero (by decide) hs
  have hcycle : bd ℤ b = 0 := by
    have hh := congrArg (bd ℤ) hb
    rw [bd_bd,map_smul] at hh
    ext s
    have hs := congrArg (fun a : Finset V →₀ ℤ => a s) hh
    change (0 : ℤ) = 2 * (bd ℤ b) s at hs
    change (bd ℤ b) s = 0
    omega
  let c : cycles ℤ S n := ⟨b,(mem_cycles).2 ⟨hsup,hcycle⟩⟩
  refine ⟨homClass ℤ S n c, ?_, ?_⟩
  · intro h
    obtain ⟨w,hwS,hw⟩ := homClass_eq_zero_iff.mp h
    exact hn w hwS hw
  · rw [← map_smul, homClass_eq_zero_iff]
    exact ⟨z,hz,hb⟩


/-- Integer column orientation sign for the normalized pentagon block. -/
def pentagonColSign (C : Finset V) (v : Fin 5 → V) (i : Fin 5) : ℤ :=
  (-1 : ℤ)^C.card *
    oriented ℤ (pentagonFacetList C v i) (pentagonFacet C v i)

omit [Fintype V] in
/-- The column sign is a unit. -/
lemma pentagonColSign_sq {C : Finset V} {v : Fin 5 → V}
    (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (i : Fin 5) :
    pentagonColSign C v i * pentagonColSign C v i = 1 := by
  unfold pentagonColSign
  rw [← pentagonFacetList_toFinset]
  rcases oriented_apply_toFinset_eq_or ℤ (pentagonFacetList_nodup hv hC i) with h | h
  <;> rw [h]
  <;> calc
    _ = ((-1 : ℤ)^C.card) * ((-1 : ℤ)^C.card) := by ring
    _ = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp

omit [Fintype V] in
/-- The pentagon block of the integral boundary matrix after normalization by the signs. -/
lemma pentagon_normalized_bdFace {C : Finset V} {v : Fin 5 → V}
    (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (i j : Fin 5) :
    pentagonRidgeSign C v j * bdFace ℤ (pentagonFacet C v i) (pentagonRidge C v j) =
      pentagonColSign C v i * (if j=i ∨ j=i+1 then 1 else 0) := by
  have ho : oriented ℤ (pentagonFacetList C v i) =
      oriented ℤ (pentagonFacetList C v i) (pentagonFacet C v i) •
        Finsupp.single (pentagonFacet C v i) 1 := by
    simpa only [pentagonFacetList_toFinset] using oriented_eq_smul ℤ (pentagonFacetList C v i)
  have hp := pentagon_reoriented_row_projection hv hC i j
  rw [ho, map_smul, map_smul, bd_single_one,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at hp
  have hproj : pentagonRidgeSign C v j *
      (pentagonColSign C v i * bdFace ℤ (pentagonFacet C v i) (pentagonRidge C v j)) =
      if j=i ∨ j=i+1 then 1 else 0 := by
    simpa only [pentagonColSign,mul_assoc] using hp
  calc
    _ = (pentagonColSign C v i * pentagonColSign C v i) *
        (pentagonRidgeSign C v j * bdFace ℤ (pentagonFacet C v i) (pentagonRidge C v j)) := by
      rw [pentagonColSign_sq hv hC,one_mul]
    _ = pentagonColSign C v i * (pentagonRidgeSign C v j *
      (pentagonColSign C v i * bdFace ℤ (pentagonFacet C v i) (pentagonRidge C v j))) := by ring
    _ = _ := by rw [hproj]

omit [Fintype V] in
/-- The boundary of a face vanishes on sets that are not contained in it. -/
lemma int_bdFace_zero_if_not_subset (θ r : Finset V) (h : ¬ r ⊆ θ) :
    bdFace ℤ θ r = 0 := by
  rw [bdFace_apply]
  apply Finset.sum_eq_zero
  intro v _
  have hn : θ.erase v ≠ r := fun he => h (he ▸ Finset.erase_subset _ _)
  simp [hn]

omit [Fintype V] in
/-- Isolation along the designated ridges makes every integral cycle vanish
on all five designated facet coefficients. -/
theorem pentagon_kernel_zero_chain {C : Finset V} {v : Fin 5 → V}
    (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (c : Finset V →₀ ℤ)
    (hAllowed : ∀ θ ∈ c.support, (∃ i, θ = pentagonFacet C v i) ∨
        (∀ j, ¬ pentagonRidge C v j ⊆ θ))
    (hz : bd ℤ c = 0) (i : Fin 5) :
    c (pentagonFacet C v i) = 0 := by
  classical
  let P : Finset (Finset V) := Finset.univ.image (pentagonFacet C v)
  let x : Fin 5 → ℤ := fun k => pentagonColSign C v k * c (pentagonFacet C v k)
  have hrow (j : Fin 5) :
      (∑ k : Fin 5, if j=k ∨ j=k+1 then x k else 0) = 0 := by
    let G : Finset V → ℤ := fun θ =>
      c θ * (pentagonRidgeSign C v j * bdFace ℤ θ (pentagonRidge C v j))
    have hbd : pentagonRidgeSign C v j * bd ℤ c (pentagonRidge C v j) =
        ∑ θ ∈ c.support, G θ := by
      rw [bd,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro θ _
      simp only [G,Finsupp.smul_apply,smul_eq_mul]
      ring
    have hsumC : (∑ θ ∈ c.support, G θ) = ∑ θ ∈ c.support ∪ P, G θ := by
      apply Finset.sum_subset Finset.subset_union_left
      intro θ _ hθ
      have hh : c θ = 0 := by
        by_contra hn
        exact hθ (Finsupp.mem_support_iff.mpr hn)
      simp [G,hh]
    have hsumP : (∑ θ ∈ P, G θ) = ∑ θ ∈ c.support ∪ P, G θ := by
      apply Finset.sum_subset Finset.subset_union_right
      intro θ hm hn
      have hθ : θ ∈ c.support := (Finset.mem_union.mp hm).resolve_right hn
      have ha := hAllowed θ hθ
      have hav : ∀ j, ¬ pentagonRidge C v j ⊆ θ := ha.resolve_left (by
        rintro ⟨k,rfl⟩
        exact hn (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
      simp [G,int_bdFace_zero_if_not_subset _ _ (hav j)]
    rw [hz] at hbd
    simp only [Finsupp.zero_apply,mul_zero] at hbd
    rw [hsumC,← hsumP] at hbd
    have hh : (∑ θ ∈ P, G θ) = ∑ k : Fin 5, G (pentagonFacet C v k) := by
      unfold P
      rw [Finset.sum_image]
      exact (pentagonFacet_injective hv hC).injOn
    rw [hh] at hbd
    calc
      _ = ∑ k : Fin 5, G (pentagonFacet C v k) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [G,x]
        rw [pentagon_normalized_bdFace hv hC]
        split_ifs <;> ring
      _ = 0 := hbd.symm
  have hxy (j : Fin 5) : x j + x (j+1) = 0 := by
    have he : ∀ j k : Fin 5, (j+1=k ∨ j+1=k+1) ↔ k=j ∨ k=j+1 := by decide
    have h := hrow (j+1)
    simp only [he] at h
    rw [← Finset.sum_filter] at h
    have hs : (Finset.univ : Finset (Fin 5)).filter (fun k => k=j ∨ k=j+1) =
        {j,j+1} := by ext k; simp
    rw [hs] at h
    have hne : ∀ j : Fin 5, j ≠ j+1 := by decide
    simpa [hne j] using h
  have hx : x i = 0 := pentagon_sum_kernel_zero x hxy i
  have hne : pentagonColSign C v i ≠ 0 := by
    intro h
    have hh := pentagonColSign_sq hv hC i
    simp [h] at hh
  exact (mul_eq_zero.mp hx).resolve_left hne


omit [Fintype V] in
/-- The boundary of a triangle modulo two. -/
lemma modTwo_triangle_boundary (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bdFace (ZMod 2) {a,b,c} =
      Finsupp.single {b,c} 1 + Finsupp.single {a,c} 1 + Finsupp.single {a,b} 1 := by
  classical
  have hb : ({a,b,c} : Finset V).erase b = {a,c} := by
    rw [Finset.erase_insert_of_ne hab, Finset.erase_insert (by simp [hbc])]
  have hc : ({a,b,c} : Finset V).erase c = {a,b} := by
    rw [Finset.erase_insert_of_ne hac,Finset.erase_insert_of_ne hbc]
    simp
  simp [bdFace,sgn,show (-1 : ZMod 2) = 1 by decide, hab,hac,hbc,
    Finset.sum_insert,add_assoc,hb,hc]

/-- The five distinguished facets, with coefficient one modulo two. -/
def pentagonModChain (C : Finset V) (v : Fin 5 → V) : Finset V →₀ ZMod 2 :=
  ∑ i : Fin 5, Finsupp.single (pentagonFacet C v i) 1

omit [Fintype V] in
/-- The chain of the pentagon has coefficient one on each of its triangles. -/
lemma pentagonModChain_apply_facet {C : Finset V} {v : Fin 5 → V}
    (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (j : Fin 5) :
    pentagonModChain C v (pentagonFacet C v j) = 1 := by
  classical
  simp [pentagonModChain,Finsupp.finsetSum_apply,Finsupp.single_apply,
    (pentagonFacet_injective hv hC).eq_iff]

/-- The boundary modulo two of the sum of the five triangles of the pentagon. -/
def pentagonResidual (v : Fin 5 → V) : Finset V →₀ ZMod 2 :=
  bd (ZMod 2) (pentagonModChain ∅ v)

/-- The diagonal `{v i, v (i+2)}` of the pentagon. -/
def pentagonDiagonal (v : Fin 5 → V) (i : Fin 5) : Finset V :=
  {v i, v (i+2)}

omit [Fintype V] in
/-- The residual modulo two is the sum of the five diagonals. -/
lemma pentagonResidual_eq (v : Fin 5 → V) (hv : Function.Injective v) :
    pentagonResidual v = ∑ i : Fin 5, Finsupp.single (pentagonDiagonal v i) 1 := by
  classical
  have hfaces (i : Fin 5) :
      bdFace (ZMod 2) (pentagonFacet ∅ v i) =
        Finsupp.single (pentagonRidge ∅ v (i+1)) 1 +
        Finsupp.single (pentagonDiagonal v i) 1 +
        Finsupp.single (pentagonRidge ∅ v i) 1 := by
    have hh : ∀ i : Fin 5, i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 := by decide
    have hi := hh i
    have hwrap : i+1+1 = i+2 := by omega
    simpa [pentagonFacet,pentagonRidge,pentagonJoin,pentagonTriple,pentagonPair,
      pentagonDiagonal,hwrap] using
      modTwo_triangle_boundary (v i) (v (i+1)) (v (i+2))
        (fun h => hi.1 (hv h)) (fun h => hi.2.1 (hv h)) (fun h => hi.2.2 (hv h))
  unfold pentagonResidual pentagonModChain
  rw [map_sum]
  simp only [bd_single_one,hfaces,Finset.sum_add_distrib]
  have hh : (∑ i : Fin 5, Finsupp.single (pentagonRidge ∅ v (i+1)) (1 : ZMod 2)) =
      ∑ i : Fin 5, Finsupp.single (pentagonRidge ∅ v i) (1 : ZMod 2) :=
    by
      have h := Equiv.sum_comp (Equiv.addRight (1 : Fin 5))
        (fun i : Fin 5 => Finsupp.single (pentagonRidge ∅ v i) (1 : ZMod 2))
      exact h
  rw [hh,add_right_comm]
  have hzero : (∑ i : Fin 5, Finsupp.single (pentagonRidge ∅ v i) (1 : ZMod 2)) +
      (∑ i : Fin 5, Finsupp.single (pentagonRidge ∅ v i) (1 : ZMod 2)) = 0 := by
    ext s
    simp only [Finsupp.add_apply,Finsupp.zero_apply,← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide,zero_mul]
  rw [hzero,zero_add]

omit [Fintype V] in
/-- The support of a sum of indicator chains with coefficient one. -/
lemma support_finset_sum_single {J : Type*} [Fintype J] (f : J → Finset V) :
    (∑ j : J, Finsupp.single (f j) (1 : ZMod 2)).support ⊆ Finset.univ.image f := by
  classical
  intro s hs
  by_contra h
  have hn (j : J) : f j ≠ s := fun he => h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩)
  exact (Finsupp.mem_support_iff.mp hs) (by
    simp [Finsupp.finsetSum_apply,hn])

omit [Fintype V] in
/-- The residual has at most five edges in its support, none of them an edge of the pentagon. -/
theorem pentagonResidual_support (v : Fin 5 → V) (hv : Function.Injective v) :
    (pentagonResidual v).support.card ≤ 5 ∧
      ∀ s ∈ (pentagonResidual v).support, s.card = 2 ∧
        ∀ j, s ≠ pentagonRidge ∅ v j := by
  classical
  have hsub : (pentagonResidual v).support ⊆ Finset.univ.image (pentagonDiagonal v) := by
    rw [pentagonResidual_eq v hv]
    exact support_finset_sum_single _
  constructor
  · exact (Finset.card_le_card hsub).trans (by
      simpa using (Finset.card_image_le :
        (Finset.univ.image (pentagonDiagonal v)).card ≤ (Finset.univ : Finset (Fin 5)).card))
  · intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hsub hs)
    constructor
    · have hne : ∀ i : Fin 5, i ≠ i+2 := by decide
      exact Finset.card_pair (fun h => hne i (hv h))
    · intro j h
      have hh : ({i,i+2} : Finset (Fin 5)).image v = (pentagonPair j).image v := by
        simpa [pentagonDiagonal,pentagonRidge,pentagonJoin,pentagonPair] using h
      have hne : ∀ i j : Fin 5, ({i,i+2} : Finset (Fin 5)) ≠ pentagonPair j := by decide
      exact hne i j ((Finset.image_injective hv) hh)

omit [Fintype V] in
/-- The residual is a cycle modulo two. -/
theorem pentagonResidual_cycle (v : Fin 5 → V) :
    bd (ZMod 2) (pentagonResidual v) = 0 := bd_bd _ _



omit [Fintype V] in
/-- **Torsion from a filled pentagon.** The integral reduced homology `H̃_1` of the complex with
complete lower skeleton and the triangles of `X` has an element of order two if `X` contains an
isolated pentagon whose residual modulo two is the boundary of a chain of triangles of `X` that
contain no edge of the pentagon. -/
theorem torsion_of_pentagon_modTwo_fill
    (X : Finset (Finset V)) (hX : ∀ θ ∈ X, θ.card = 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (hPresent : ∀ i, pentagonFacet ∅ v i ∈ X)
    (hIsolation : ∀ θ ∈ X, (∃ i, θ = pentagonFacet ∅ v i) ∨
      (∀ j, ¬ pentagonRidge ∅ v j ⊆ θ))
    (ext : Finset V →₀ ZMod 2) (hext : bd (ZMod 2) ext = pentagonResidual v)
    (hExt : ∀ θ ∈ ext.support, θ ∈ X ∧ ∀ j, ¬ pentagonRidge ∅ v j ⊆ θ) :
    ∃ u : RedHom ℤ (lmFaceFamily 2 X) 1, u ≠ 0 ∧ (2 : ℤ) • u = 0 := by
  classical
  have hC : ∀ i, v i ∉ (∅ : Finset V) := by simp
  let S := lmFaceFamily 2 X
  let z := pentagonModChain ∅ v - ext
  have hzcycle : bd (ZMod 2) z = 0 := by
    simp [z,map_sub,hext,pentagonResidual]
  have hextZero : ext (pentagonFacet ∅ v 0) = 0 := by
    by_contra hn
    have hh := (hExt _ (Finsupp.mem_support_iff.mpr hn)).2 0
    exact hh ((pentagonRidge_subset_facet_iff hv hC 0 0).mpr (Or.inl rfl))
  have hzw : z (pentagonFacet ∅ v 0) = 1 := by
    simp [z,Finsupp.sub_apply,hextZero,pentagonModChain_apply_facet hv hC]
  let a := integralLift z
  have haz : modTwoChain a = z := modTwoChain_integralLift z
  have hazero : modTwoChain (bd ℤ a) = 0 := by
    rw [modTwoChain_bd,haz,hzcycle]
  obtain ⟨b,hb⟩ := exists_half_chain (bd ℤ a) hazero
  have haSupp : supp ℤ S 3 a := by
    rw [supp_iff]
    intro θ hθ
    have hzs : θ ∈ z.support :=
      integralLift_support z (Finsupp.mem_support_iff.mpr hθ)
    have hXθ : θ ∈ X := by
      by_cases hp : pentagonModChain ∅ v θ = 0
      · have he : ext θ ≠ 0 := by
          intro hh
          apply Finsupp.mem_support_iff.mp hzs
          simp [z,Finsupp.sub_apply,hp,hh]
        exact (hExt θ (Finsupp.mem_support_iff.mpr he)).1
      · have hsub : (pentagonModChain ∅ v).support ⊆
          Finset.univ.image (pentagonFacet ∅ v) := support_finset_sum_single _
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp
          (hsub (Finsupp.mem_support_iff.mpr hp))
        exact hPresent i
    exact ⟨Or.inr ⟨θ,hXθ,Finset.Subset.rfl⟩, hX θ hXθ⟩
  refine redHom_two_torsion_of_even_boundary (lmFaceFamily_lower 2 X) 1 a b
    haSupp hb.symm ?_
  intro w hw hwb
  let c := a - (2 : ℤ) • w
  have hcCycle : bd ℤ c = 0 := by
    simp only [c,map_sub,map_smul,hwb,hb.symm,sub_self]
  have hcSupp : supp ℤ S 3 c := by
    change c ∈ Finsupp.supported ℤ ℤ (faces S 3)
    exact Submodule.sub_mem _ haSupp (Submodule.smul_mem _ _ hw)
  have hcAllowed : ∀ θ ∈ c.support, (∃ i, θ = pentagonFacet ∅ v i) ∨
      (∀ j, ¬ pentagonRidge ∅ v j ⊆ θ) := by
    intro θ hθ
    have hh := (supp_iff ℤ).mp hcSupp θ (Finsupp.mem_support_iff.mp hθ)
    exact hIsolation θ ((mem_lmFaceFamily_top 2 X hX hh.2).mp hh.1)
  have hker : c (pentagonFacet ∅ v 0) = 0 :=
    pentagon_kernel_zero_chain hv hC c hcAllowed hcCycle 0
  have hred : modTwoChain c = z := by
    simp only [c,map_sub,map_zsmul,haz]
    have hz : (2 : ℤ) • modTwoChain w = 0 := by
      ext θ
      simp [Finsupp.smul_apply,zsmul_eq_mul,show (2 : ZMod 2) = 0 by decide]
    rw [hz,sub_zero]
  have h := congrArg (fun c : Finset V →₀ ZMod 2 => c (pentagonFacet ∅ v 0)) hred
  simp only [modTwoChain_apply,hker,Int.cast_zero,hzw] at h
  exact zero_ne_one h

end TopComb.RandomGraph
