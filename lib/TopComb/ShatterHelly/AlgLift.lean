module

public import TopComb.ShatterHelly.AlgCount
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Module.Projective

/-!
# Lifting cycles through the stages

The chosen points span a space of cycles of degree zero in the complex of the first finite diagram,
one for every exponent vector of degree `d + 1` whose support is an intersecting set. The
components `v I` with `|I| ≤ r` of a cycle in the Koszul complex are constructed one Koszul degree
at a time, and the diagram `D r` is replaced by `D (r + 1)` in every step. The obstruction to the
step is a class in the homology of `D r` in degree `r` that may be replaced by its image in the
homology of `D (r + 1)`. So the step is possible on a subspace whose codimension is at most
`t.choose (r + 1)` times the rank of the map on homology (`exists_lift_succ`). This is the dual form
of the filtration by the subspaces `Z^r`.
-/

@[expose] public section

open Finset Module

namespace TopComb.ShatterHelly

open TopComb.AlgebraicHelly TopComb.AlgebraicHelly.SubchainDiagram

universe u v w

/-- The part of the differential that comes from the forms has square zero. -/
theorem famDelta_famDelta {K : Type u} [Field K] {L : Type w} [AddCommGroup L] [Module K L]
    (P : GradedComplex.{u, v, w} K L) (l : ℕ → L) (v : Finset ℕ → P.carrier) (I : Finset ℕ)
    (hv : ∀ J ⊆ I, ∃ h j, v J ∈ P.G h j) :
    famDelta P l (famDelta P l v) I = 0 := by
  classical
  simp only [famDelta, map_sum, map_smul, smul_sum, smul_smul]
  rw [sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, k⟩ hx
    obtain ⟨hi, hk⟩ := mem_sigma.mp hx
    obtain ⟨hki, hk⟩ := mem_erase.mp hk
    obtain ⟨h, j, hG⟩ := hv ((I.erase i).erase k) ((erase_subset _ _).trans (erase_subset _ _))
    dsimp only at *
    rw [erase_right_comm (a := k) (b := i), P.act_act (l k) (l i) hG, ← add_smul,
      kosSign_erase_antisymm hi hk hki.symm, neg_add_cancel, zero_smul]
  · rintro ⟨i, k⟩ hx _ h
    obtain ⟨-, hk⟩ := mem_sigma.mp hx
    exact ne_of_mem_erase hk (congrArg Sigma.fst h)
  · rintro ⟨i, k⟩ hx
    obtain ⟨hi, hk⟩ := mem_sigma.mp hx
    obtain ⟨hki, hk⟩ := mem_erase.mp hk
    exact mem_sigma.mpr ⟨hk, mem_erase.mpr ⟨hki.symm, hi⟩⟩
  · rintro ⟨i, k⟩ _
    rfl

/-- A linear choice of preimages in a subspace. -/
theorem exists_linear_lift {K : Type*} [Field K] {X M N : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (g : X →ₗ[K] M) (f : N →ₗ[K] M)
    (Y : Submodule K N) (H : ∀ x, ∃ y ∈ Y, f y = g x) :
    ∃ s : X →ₗ[K] N, (∀ x, s x ∈ Y) ∧ ∀ x, f (s x) = g x := by
  let f' := f.domRestrict Y
  have hg : ∀ x, g x ∈ LinearMap.range f' := fun x => by
    obtain ⟨y, hy, hy'⟩ := H x
    exact ⟨⟨y, hy⟩, hy'⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f'.rangeRestrict (g.codRestrict _ hg)
    f'.surjective_rangeRestrict
  refine ⟨Y.subtype.comp s, fun x => (s x).2, fun x => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hs x)

variable {K : Type u} [Field K] {n : ℕ}
variable {E : ℕ → Type v} [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
variable {bd : ∀ q, E (q + 1) →ₗ[K] E q}

/-- The part of the differential of a family that comes from the forms, for the complex of a
diagram. It depends on the family only. -/
noncomputable def formD (l : ℕ → Fin n → K) (v : Fam n E) (I : Finset ℕ) :
    (Fin n → ℕ) → ∀ q, E q :=
  ∑ i ∈ I, kosSign K i I • baseAct E (nonemptySets n) (l i) (v (I.erase i))

section

variable (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) (V : Diagram n bd) {l : ℕ → Fin n → K}

include hbd in
theorem formD_mem {v : Fam n E} {I : Finset ℕ} {h j : ℤ}
    (hv : ∀ i ∈ I, v (I.erase i) ∈ baseG V (nonemptySets n) h j) :
    formD l v I ∈ baseG V (nonemptySets n) h (j - 1) :=
  sum_mem fun i hi => Submodule.smul_mem _ _
    ((base hbd V (nonemptySets n) ordConnected_nonemptySets).act_mem (l i) (hv i hi))

include hbd in
theorem baseD_formD {v : Fam n E} {I : Finset ℕ} {h j : ℤ} (r : K)
    (hv : ∀ J ⊆ I, ∃ h j, v J ∈ baseG V (nonemptySets n) h j)
    (hv' : ∀ i ∈ I, v (I.erase i) ∈ baseG V (nonemptySets n) h j)
    (hD : ∀ i ∈ I, baseD n bd (v (I.erase i)) = r • formD l v (I.erase i)) :
    baseD n bd (formD l v I) = 0 := by
  let P := base hbd V (nonemptySets n) ordConnected_nonemptySets
  have h1 : baseD n bd (formD l v I) = r • famDelta P l (famDelta P l v) I := by
    rw [formD, map_sum, famDelta, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul, smul_comm]
    congr 1
    have h2 := P.act_D (l i) (hv' i hi)
    refine h2.symm.trans ?_
    refine Eq.trans ?_ (map_smul (P.act (l i)) r _)
    exact congrArg (P.act (l i)) (hD i hi)
  rw [h1, famDelta_famDelta P l v I hv]
  exact smul_zero (A := P.carrier) r

theorem famD_base (v : Fam n E) (I : Finset ℕ) :
    famD (base hbd V (nonemptySets n) ordConnected_nonemptySets) l v I =
      (-1 : K) ^ I.card • baseD n bd (v I) + formD l v I := rfl

end

theorem formD_congr {l : ℕ → Fin n → K} {v v' : Fam n E} {I : Finset ℕ}
    (h : ∀ i ∈ I, v (I.erase i) = v' (I.erase i)) : formD l v I = formD l v' I :=
  sum_congr rfl fun i hi => by rw [h i hi]

theorem baseG_mono_diagram {V V' : Diagram n bd}
    (h : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, V.V S q ≤ V'.V S q) {i j : ℤ} :
    baseG V (nonemptySets n) i j ≤ baseG V' (nonemptySets n) i j := by
  intro f hf a q
  refine ⟨?_, (hf a q).2⟩
  by_cases ha : (msupp a).Nonempty
  · exact h _ ha q (hf a q).1
  · rw [eq_zero_of_mem_baseG hf q ha]
    exact zero_mem _

theorem card_msupp_le (a : Fin n → ℕ) : (msupp a).card ≤ ∑ i, a i := by
  rw [card_eq_sum_ones]
  refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset (subset_univ _))
  exact Nat.one_le_iff_ne_zero.mpr (mem_msupp.mp hi)

theorem msupp_nonempty {a : Fin n → ℕ} (h : 1 ≤ ∑ i, a i) : (msupp a).Nonempty := by
  by_contra h1
  rw [not_nonempty_iff_eq_empty] at h1
  have : ∑ i, a i = 0 := sum_eq_zero fun i _ => by
    by_contra h5
    have := mem_msupp.mpr h5
    simp [h1] at this
  omega

/-- A family of linear maps into the families of chains: for every element `x` of `X` the chains
`L x I` with `|I| ≤ r` satisfy the equations of a cycle of homological degree zero and internal
degree `N` in the Koszul complex of the diagram `V`. -/
structure PartialLift (V : Diagram n bd) (l : ℕ → Fin n → K) (t N r : ℕ) {X : Type*}
    [AddCommGroup X] [Module K X] (L : X →ₗ[K] Fam n E) : Prop where
  mem : ∀ x I, I ⊆ range t → I.card ≤ r → L x I ∈ baseG V (nonemptySets n) I.card (N - I.card)
  cycle : ∀ x I, I ⊆ range t → I.card ≤ r →
    (-1 : K) ^ I.card • baseD n bd (L x I) + formD l (L x) I = 0
  zero : ∀ x I, ¬(I ⊆ range t ∧ I.card ≤ r) → L x I = 0

section Step

variable {V V' : Diagram n bd} {l : ℕ → Fin n → K} {t N r : ℕ} {X : Type u}
  [AddCommGroup X] [Module K X] {L : X →ₗ[K] Fam n E}

theorem PartialLift.obstruction_mem (hL : PartialLift V l t N r L)
    (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) (x : X) {I : Finset ℕ} (hI : I ⊆ range t)
    (hr : I.card = r + 1) :
    formD l (L x) I ∈ baseG V (nonemptySets n) r (N - (r + 1 : ℕ)) := by
  have h1 := formD_mem (l := l) (v := L x) (I := I) (h := r) (j := N - r) hbd V fun i hi => by
    have h2 := hL.mem x (I.erase i) ((erase_subset _ _).trans hI) (by
      rw [card_erase_of_mem hi]; omega)
    rwa [card_erase_of_mem hi, hr, Nat.add_sub_cancel] at h2
  rwa [show (N : ℤ) - (r + 1 : ℕ) = N - r - 1 by push_cast; ring]

theorem PartialLift.obstruction_cycle (hL : PartialLift V l t N r L)
    (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) (x : X) {I : Finset ℕ} (hI : I ⊆ range t)
    (hr : I.card = r + 1) (a : Fin n → ℕ) :
    formD l (L x) I a r ∈ V.cycleSpace (msupp a) r := by
  refine ⟨(hL.obstruction_mem hbd x hI hr a r).1, ?_⟩
  cases r with
  | zero => exact Submodule.mem_top
  | succ s =>
    have hs {i : ℕ} (hi : i ∈ I) : (I.erase i).card = s + 1 := by
      rw [card_erase_of_mem hi]; omega
    have h1 : baseD n bd (formD l (L x) I) = 0 := by
      refine baseD_formD (h := (s + 1 : ℕ)) (j := N - (s + 1 : ℕ)) hbd V (-(-1) ^ (s + 1))
        (fun J hJ => ?_) (fun i hi => ?_) fun i hi => ?_
      · by_cases h2 : J.card ≤ s + 1
        · exact ⟨_, _, hL.mem x J (hJ.trans hI) h2⟩
        · exact ⟨0, 0, by rw [hL.zero x J fun h => h2 h.2]; exact zero_mem _⟩
      · have h2 := hL.mem x (I.erase i) ((erase_subset _ _).trans hI) (hs hi).le
        rwa [hs hi] at h2
      · have h2 := hL.cycle x (I.erase i) ((erase_subset _ _).trans hI) (hs hi).le
        rw [hs hi] at h2
        rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h2, smul_smul,
          neg_one_pow_mul_self, one_smul]
    exact congrFun (congrFun h1 a) s

variable [FiniteDimensional K X]

/-- **One step.** Partial lifts up to Koszul degree `r` in the diagram `V` can be extended, on a
subspace, to partial lifts up to Koszul degree `r + 1` in the larger diagram `V'`. The codimension
of the subspace is at most the rank of the map on homology in degree `r`, summed over the exponent
vectors of degree `N - (r + 1)`, times `t.choose (r + 1)`. -/
theorem exists_lift_succ (hbd : ∀ q x, bd q (bd (q + 1) x) = 0)
    (hVV : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, V.V S q ≤ V'.V S q)
    (hL : PartialLift V l t N r L) (hN : r + 1 < N) (b : Finset (Fin n) → ℕ)
    (hb : ∀ S : Finset (Fin n), S.Nonempty → S.card + (r + 1) ≤ N → RankLE V V' S r (b S)) :
    ∃ (X' : Submodule K X) (L' : X' →ₗ[K] Fam n E), PartialLift V' l t N (r + 1) L' ∧
      (∀ x, L' x ∅ = L x ∅) ∧
      finrank K X ≤ finrank K X' +
        t.choose (r + 1) * ∑ a ∈ degSet n (N - (r + 1)), b (msupp a) := by
  classical
  let J := powersetCard (r + 1) (range t)
  let A := degSet n (N - (r + 1))
  have hJ (p : ↥(J ×ˢ A)) : p.1.1 ⊆ range t ∧ p.1.1.card = r + 1 :=
    mem_powersetCard.mp (mem_product.mp p.2).1
  have hA (p : ↥(J ×ˢ A)) : ∑ i, p.1.2 i = N - (r + 1) := mem_degSet.mp (mem_product.mp p.2).2
  have hA' (p : ↥(J ×ˢ A)) : (msupp p.1.2).Nonempty :=
    msupp_nonempty (by rw [hA p]; omega)
  have hR (p : ↥(J ×ˢ A)) := hb (msupp p.1.2) (hA' p) (by
    have h1 := card_msupp_le p.1.2
    rw [hA p] at h1
    omega)
  choose θ hθ using hR
  let o (I : Finset ℕ) (a : Fin n → ℕ) : X →ₗ[K] E r :=
    ∑ i ∈ I, kosSign K i I • (((LinearMap.proj r).comp (LinearMap.proj a)).comp
      ((baseAct E (nonemptySets n) (l i)).comp ((LinearMap.proj (I.erase i)).comp L)))
  have ho (I : Finset ℕ) (a : Fin n → ℕ) (x : X) : o I a x = formD l (L x) I a r := by
    simp only [o, formD, LinearMap.sum_apply, Finset.sum_apply]
    rfl
  let o' (p : ↥(J ×ˢ A)) : X →ₗ[K] ↥(V.cycleSpace (msupp p.1.2) r) :=
    (o p.1.1 p.1.2).codRestrict _ fun x => by
      rw [ho]
      exact hL.obstruction_cycle hbd x (hJ p).1 (hJ p).2 _
  let Θ : X →ₗ[K] ∀ p : ↥(J ×ˢ A), Fin (b (msupp p.1.2)) → K :=
    LinearMap.pi fun p => (θ p).comp (o' p)
  have hs (p : ↥(J ×ˢ A)) := exists_linear_lift
    ((o p.1.1 p.1.2).comp (LinearMap.ker Θ).subtype) (bd r) (V'.V (msupp p.1.2) (r + 1))
    fun x => by
      have h1 : θ p (o' p x.1) = 0 := congrFun (LinearMap.mem_ker.mp x.2) p
      exact Submodule.mem_map.mp (hθ p _ h1)
  choose s hs1 hs2 using hs
  let L' : ↥(LinearMap.ker Θ) →ₗ[K] Fam n E := LinearMap.pi fun I =>
    if I.card = r + 1 then LinearMap.pi fun a =>
      if h : (I, a) ∈ J ×ˢ A then
        (LinearMap.single K E (r + 1)).comp ((-(-1 : K) ^ (r + 1)) • s ⟨(I, a), h⟩)
      else 0
    else ((LinearMap.proj I).comp L).comp (LinearMap.ker Θ).subtype
  have hL1 (x : ↥(LinearMap.ker Θ)) {I : Finset ℕ} (h : I.card ≠ r + 1) : L' x I = L x.1 I := by
    simp [L', h]
  have hL2 (x : ↥(LinearMap.ker Θ)) {I : Finset ℕ} {a : Fin n → ℕ} (h : (I, a) ∈ J ×ˢ A) :
      L' x I a = Pi.single (r + 1) ((-(-1 : K) ^ (r + 1)) • s ⟨(I, a), h⟩ x) := by
    have h1 : I.card = r + 1 := (hJ ⟨(I, a), h⟩).2
    simp only [L', LinearMap.pi_apply, h1, ite_true, h, dite_true]
    rfl
  have hL3 (x : ↥(LinearMap.ker Θ)) {I : Finset ℕ} {a : Fin n → ℕ} (h1 : I.card = r + 1)
      (h : (I, a) ∉ J ×ˢ A) : L' x I a = 0 := by
    simp only [L', LinearMap.pi_apply, h1, ite_true, h, dite_false]
    rfl
  refine ⟨LinearMap.ker Θ, L', ⟨fun x I hI hr => ?_, fun x I hI hr => ?_, fun x I hI => ?_⟩,
    fun x => hL1 x (by simp), ?_⟩
  · by_cases h1 : I.card = r + 1
    · intro a q
      by_cases h2 : (I, a) ∈ J ×ˢ A
      · rw [hL2 x h2]
        rcases eq_or_ne q (r + 1) with rfl | hq
        · rw [Pi.single_eq_same]
          refine ⟨Submodule.smul_mem _ _ (hs1 ⟨(I, a), h2⟩ x), fun _ => ⟨by rw [h1], ?_, ?_⟩⟩
          · have := hA ⟨(I, a), h2⟩
            dsimp only at this
            rw [this, h1]
            omega
          · exact hA' ⟨(I, a), h2⟩
        · rw [Pi.single_eq_of_ne hq]
          exact ⟨zero_mem _, fun h => (h rfl).elim⟩
      · rw [hL3 x h1 h2]
        exact ⟨zero_mem _, fun h => (h rfl).elim⟩
    · rw [hL1 x h1]
      exact baseG_mono_diagram hVV (hL.mem x.1 I hI (by omega))
  · have h0 : formD l (L' x) I = formD l (L x.1) I := formD_congr fun i hi => hL1 x (by
      have h2 := card_erase_add_one hi
      omega)
    rw [h0]
    by_cases h1 : I.card = r + 1
    · have h3 := hL.obstruction_mem hbd x.1 hI h1
      funext a q
      rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, baseD_apply, h1]
      by_cases h2 : (I, a) ∈ J ×ˢ A
      · rw [hL2 x h2]
        rcases eq_or_ne q r with rfl | hq
        · rw [Pi.single_eq_same, map_smul, smul_smul, mul_neg, neg_one_pow_mul_self, neg_one_smul,
            hs2, LinearMap.comp_apply, ho]
          exact neg_add_cancel _
        · rw [Pi.single_eq_of_ne (by omega), map_zero, smul_zero, zero_add]
          by_contra h4
          exact hq (by exact_mod_cast ((h3 a q).2 h4).1)
      · rw [hL3 x h1 h2, Pi.zero_apply, map_zero, smul_zero, zero_add]
        by_contra h4
        have h5 := ((h3 a q).2 h4).2.1
        exact h2 (mem_product.mpr ⟨mem_powersetCard.mpr ⟨hI, h1⟩,
          mem_degSet.mpr (show ∑ i, a i = _ by omega)⟩)
    · rw [hL1 x h1]
      exact hL.cycle x.1 I hI (by omega)
  · by_cases h1 : I.card = r + 1
    · funext a
      refine hL3 x h1 fun h2 => hI ?_
      exact ⟨(hJ ⟨(I, a), h2⟩).1, h1.le⟩
    · rw [hL1 x h1]
      exact hL.zero x.1 I fun h => hI ⟨h.1, h.2.trans r.le_succ⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker Θ
    have h2 := Submodule.finrank_le (LinearMap.range Θ)
    have h3 : finrank K (∀ p : ↥(J ×ˢ A), Fin (b (msupp p.1.2)) → K) =
        t.choose (r + 1) * ∑ a ∈ degSet n (N - (r + 1)), b (msupp a) := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_fin_fun]
      rw [Finset.sum_coe_sort (J ×ˢ A) (fun p => b (msupp p.2)), sum_product]
      dsimp only
      rw [sum_const, smul_eq_mul, card_powersetCard, card_range]
    omega

end Step

end TopComb.ShatterHelly
