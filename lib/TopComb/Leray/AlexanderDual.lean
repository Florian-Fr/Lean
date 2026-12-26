module

public import TopComb.Leray.Basic
public import TopComb.Simplicial.BierComplex

/-!
# Combinatorial Alexander duality

Let `X` be a simplicial complex on the finite set `U`. Its *Alexander dual* consists of the subsets
of `U` whose complement in `U` is not a face of `X`. Over a field, combinatorial Alexander duality
identifies `H̃ᵢ` of the dual with the dual space of `H̃ⱼ(X)` for `i + j = |U| - 3`. This file proves
the corresponding statement on vanishing.

* `TopComb.Leray.dualOn U X`: the Alexander dual on the ground set `U`; for the set of all vertices
  it is `TopComb.Bier.alexanderDual` (`TopComb.Leray.dualOn_univ`);
* `TopComb.Leray.acyc_dualOn_iff`: **combinatorial Alexander duality**: for `m + n + 1 = |U|` the
  cycles of the dual with `m` vertices bound if and only if the cycles of `X` with `n` vertices
  bound;
* `TopComb.Leray.hZero_dualOn_iff`: the same for `H̃ᵢ` and `H̃ⱼ` with `i + j + 3 = |U|`;
* `TopComb.Leray.acyc_induced_dualOn`: for a `d`-Leray complex `X` and a face `σ`, the subcomplex of
  the Alexander dual induced on the complement of `σ` has no reduced homology in degrees at most `|U
  ∖ σ| - d - 3`.

The proof separates a cycle of the dual that is not a boundary from the boundaries by a linear form,
and translates the linear form into a chain on the complements.

## References

* A. Björner, M. Tancer, *Note: Combinatorial Alexander duality — a short and elementary proof*,
  Discrete Comput. Geom. 42 (2009), 586–593.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

section Dual

variable {α : Type*} [DecidableEq α]

/-- The **Alexander dual** of `X` on the ground set `U`: the subsets of `U` whose complement in `U`
is not a face of `X`. -/
def dualOn (U : Finset α) (X : Set (Finset α)) : Set (Finset α) := {s | s ⊆ U ∧ U \ s ∉ X}

theorem mem_dualOn {U : Finset α} {X : Set (Finset α)} {s : Finset α} :
    s ∈ dualOn U X ↔ s ⊆ U ∧ U \ s ∉ X := Iff.rfl

theorem isLowerSet_dualOn (U : Finset α) {X : Set (Finset α)} (hX : IsLowerSet X) :
    IsLowerSet (dualOn U X) := fun _ _ hba ha =>
  ⟨hba.trans ha.1, fun h => ha.2 (hX (sdiff_subset_sdiff (Subset.refl U) hba) h)⟩

theorem dualOn_univ [Fintype α] (X : Set (Finset α)) : dualOn univ X = Bier.alexanderDual X := by
  ext s
  rw [mem_dualOn, Bier.mem_alexanderDual, compl_eq_univ_sdiff]
  exact and_iff_right (subset_univ s)

/-- The dual of the dual is the complex. -/
theorem dualOn_dualOn {U : Finset α} {X : Set (Finset α)} (hU : ∀ s ∈ X, s ⊆ U) :
    dualOn U (dualOn U X) = X := by
  ext s
  simp only [mem_dualOn, sdiff_subset, true_and, not_not]
  constructor
  · rintro ⟨h1, h2⟩
    rwa [Finset.sdiff_sdiff_eq_self h1] at h2
  · intro h
    refine ⟨hU s h, ?_⟩
    rwa [Finset.sdiff_sdiff_eq_self (hU s h)]

/-- The subcomplex of the Alexander dual induced on the complement of `σ` is the Alexander dual of
the link of `σ`. -/
theorem dualOn_link {U σ : Finset α} {X : Set (Finset α)} (hσ : σ ⊆ U) :
    dualOn (U \ σ) (link X σ) = {s | s ∈ dualOn U X ∧ s ⊆ U \ σ} := by
  ext s
  simp only [mem_dualOn, mem_link, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1.trans sdiff_subset, fun h => h2 ⟨?_, ?_⟩⟩, h1⟩
    · exact disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (mem_sdiff.1 hx).1).2 hx'
    · convert h using 1
      ext x
      simp only [mem_union, mem_sdiff]
      have h3 : x ∈ s → x ∉ σ := fun h => (mem_sdiff.1 (h1 h)).2
      have h4 : x ∈ σ → x ∈ U := fun h => hσ h
      tauto
  · rintro ⟨⟨-, h2⟩, h1⟩
    refine ⟨h1, fun h => h2 ?_⟩
    convert h.2 using 1
    ext x
    simp only [mem_union, mem_sdiff]
    have h3 : x ∈ s → x ∉ σ := fun h => (mem_sdiff.1 (h1 h)).2
    have h4 : x ∈ σ → x ∈ U := fun h => hσ h
    tauto

end Dual

variable {α : Type*} [LinearOrder α]

/-- The full simplex on a nonempty set of vertices has no reduced homology. -/
theorem acyc_subsets [Fintype α] (R : Type*) [CommRing R] {U : Finset α} (hU : U.Nonempty) (n : ℕ) :
    Acyc R {s | s ⊆ U} n := by
  obtain ⟨v, hv⟩ := hU
  exact acyc_of_cone R (S := {s | s ⊆ U}) (v := v) (fun s hs => insert_subset hv hs) n

/-- The sign that relates the boundary of a face with the boundary of its complement in `U`. -/
def starSign (R : Type*) [CommRing R] (U s : Finset α) : R := ∏ x ∈ s, (-1) ^ pos U x

theorem starSign_mul_self (R : Type*) [CommRing R] (U s : Finset α) :
    starSign R U s * starSign R U s = 1 := by
  rw [starSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ => by rw [← mul_pow]; simp

/-- Complementary faces: the sign of deleting `v` from `s` and the sign of deleting `v` from
`(U ∖ s) ∪ {v}`. -/
theorem starSign_erase (R : Type*) [CommRing R] {U s : Finset α} {v : α} (hs : s ⊆ U) (hv : v ∈ s) :
    starSign R U (s.erase v) * sgn R s v = starSign R U s * sgn R (insert v (U \ s)) v := by
  have h1 : pos U v = pos s v + pos (insert v (U \ s)) v := by
    unfold pos
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_filter, mem_union, mem_insert, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : x ∈ s
        · exact .inl ⟨h3, h2⟩
        · exact .inr ⟨.inr ⟨h1, h3⟩, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨rfl | h1, h2⟩)
        · exact ⟨hs h1, h2⟩
        · exact absurd h2 (lt_irrefl _)
        · exact ⟨h1.1, h2⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      simp only [mem_filter, mem_insert, mem_sdiff] at hx hx'
      rcases hx'.1 with rfl | h
      · exact lt_irrefl _ hx.2
      · exact h.2 hx.1
  have h2 : starSign R U s = (-1) ^ pos U v * starSign R U (s.erase v) := by
    rw [starSign, starSign, Finset.mul_prod_erase s (fun x => (-1 : R) ^ pos U x) hv]
  have h3 := sgn_sq R (insert v (U \ s)) v
  rw [h2, h1, pow_add]
  change starSign R U (s.erase v) * sgn R s v =
    sgn R s v * sgn R (insert v (U \ s)) v * starSign R U (s.erase v) * sgn R (insert v (U \ s)) v
  linear_combination (-(starSign R U (s.erase v) * sgn R s v)) * h3

variable (K : Type*) [Field K]

/-- One direction of `TopComb.Leray.acyc_dualOn_iff`: if the cycles of `X` with `n` vertices bound,
then so do the cycles of the Alexander dual with `m` vertices. It holds for every family `X` of
subsets of `U`. -/
theorem acyc_dualOn_of_acyc [Fintype α] {U : Finset α} {X : Set (Finset α)}
    {m n : ℕ} (hmn : m + n + 1 = #U) (h : Acyc K X n) (hU : ∀ s ∈ X, s ⊆ U) :
    Acyc K (dualOn U X) m := by
  classical
  intro z hz hbz
  by_contra hne
  -- a linear form that vanishes on the boundaries but not on `z`
  let B : Submodule K (Finset α →₀ K) :=
    (Finsupp.supported K K (faces (dualOn U X) (m + 1))).map (bd K)
  have hzB : z ∉ B := by
    rintro ⟨y, hy, rfl⟩
    exact hne ⟨y, hy, rfl⟩
  obtain ⟨f, hfz, hfB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzB inferInstance
  have hf0 : ∀ s ∈ dualOn U X, #s = m + 1 → f (bdFace K s) = 0 := fun s hs hsm => by
    have h1 : f (bdFace K s) ∈ B.map f := Submodule.mem_map_of_mem
      ⟨single s 1, Finsupp.single_mem_supported K _ ⟨hs, hsm⟩, bd_single_one K s⟩
    rw [hfB] at h1
    exact h1
  -- the corresponding chain on the complements
  let c : Finset α →₀ K := Finsupp.equivFunOnFinite.symm fun t =>
    if t ⊆ U ∧ #t = n + 1 then starSign K U (U \ t) * f (single (U \ t) 1) else 0
  have hc : ∀ t, c t = if t ⊆ U ∧ #t = n + 1 then
    starSign K U (U \ t) * f (single (U \ t) 1) else 0 := fun _ => rfl
  have hcU : supp K {s | s ⊆ U} (n + 1) c := (supp_iff K).2 fun t ht => by
    rw [hc] at ht
    split_ifs at ht with h1
    · exact h1
    · exact absurd rfl ht
  have hUl : ∀ s ∈ {s | s ⊆ U}, ∀ t ⊆ s, t ∈ {s | s ⊆ U} := fun s hs t ht => ht.trans hs
  -- its boundary is a chain of `X`
  have hbc : supp K X n (bd K c) := by
    rw [supp_iff]
    intro t ht
    obtain ⟨htU, htn⟩ := (supp_iff K).1 (supp_bd K hUl hcU) t ht
    refine ⟨?_, htn⟩
    by_contra htX
    apply ht
    let s := U \ t
    have hsU : s ⊆ U := sdiff_subset
    have hUs : U \ s = t := Finset.sdiff_sdiff_eq_self htU
    have hsm : #s = m + 1 := by rw [card_sdiff_of_subset htU]; omega
    have hsD : s ∈ dualOn U X := ⟨hsU, by rwa [hUs]⟩
    rw [bd_apply]
    have h1 : ∑ v ∈ univ \ t, sgn K (insert v t) v * c (insert v t) =
        ∑ v ∈ s, sgn K (insert v t) v * c (insert v t) := by
      refine (Finset.sum_subset (sdiff_subset_sdiff (subset_univ U) (Subset.refl t))
        fun v hv hvs => ?_).symm
      have : c (insert v t) = 0 := by
        rw [hc, ite_eq_right]
        rintro ⟨h2, -⟩
        exact hvs (mem_sdiff.2 ⟨h2 (mem_insert_self v t), (mem_sdiff.1 hv).2⟩)
      rw [this, mul_zero]
    rw [h1]
    have h2 : ∀ v ∈ s, sgn K (insert v t) v * c (insert v t) =
        starSign K U s * f (sgn K s v • single (s.erase v) 1) := by
      intro v hv
      obtain ⟨hvU, hvt⟩ := mem_sdiff.1 hv
      have h3 : U \ insert v t = s.erase v := by
        ext x
        simp only [s, mem_sdiff, mem_insert, mem_erase, not_or]
        tauto
      rw [hc, ite_eq_left ⟨insert_subset hvU htU, by rw [card_insert_of_notMem hvt, htn]⟩, h3,
        map_smul, smul_eq_mul]
      have h4 := starSign_erase K hsU hv
      rw [hUs] at h4
      have h5 := sgn_sq K (insert v t) v
      have h6 := sgn_sq K s v
      linear_combination (sgn K (insert v t) v * sgn K s v * f (single (s.erase v) 1)) * h4 +
        (starSign K U s * sgn K s v * f (single (s.erase v) 1)) * h5 -
        (sgn K (insert v t) v * starSign K U (s.erase v) * f (single (s.erase v) 1)) * h6
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← map_sum]
    have h3 := hf0 s hsD hsm
    rw [bdFace] at h3
    rw [h3, mul_zero]
  -- so `c` is the sum of a chain of `X` and a boundary
  obtain ⟨w, hw, hwc⟩ := h _ hbc (bd_bd K c)
  have hUne : U.Nonempty := card_pos.1 (by omega)
  obtain ⟨y, hy, hyc⟩ := acyc_subsets K hUne (n + 1) (c - w)
    (supp_sub K hcU (supp_mono K (fun s hs => hU s hs) hw)) (by rw [map_sub, hwc, sub_self])
  -- the linear form is a coboundary
  let g : (Finset α →₀ K) →ₗ[K] K :=
    linearCombination K fun t => starSign K U t * y (U \ t)
  have hg : ∀ t, g (single t 1) = starSign K U t * y (U \ t) := fun t => by simp [g]
  have key : f z = g (bd K z) := by
    refine eq_of_supp K hz f (g ∘ₗ bd K) fun s hs hsm => ?_
    obtain ⟨hsU, hsX⟩ := hs
    have h1 : #(U \ s) = n + 1 := by rw [card_sdiff_of_subset hsU]; omega
    have h2 : c (U \ s) = starSign K U s * f (single s 1) := by
      rw [hc, ite_eq_left ⟨sdiff_subset, h1⟩, Finset.sdiff_sdiff_eq_self hsU]
    have h3 : w (U \ s) = 0 := by
      by_contra h3
      exact hsX ((supp_iff K).1 hw _ h3).1
    have h4 : bd K y (U \ s) = starSign K U s * f (single s 1) := by
      rw [hyc, Finsupp.sub_apply, h2, h3, sub_zero]
    have h5 : bd K y (U \ s) = ∑ v ∈ s, sgn K (insert v (U \ s)) v * y (insert v (U \ s)) := by
      rw [bd_apply]
      refine (Finset.sum_subset
        (fun v hv => mem_sdiff.2 ⟨mem_univ v, fun h => (mem_sdiff.1 h).2 hv⟩)
        fun v hv hvs => ?_).symm
      have : y (insert v (U \ s)) = 0 := by
        by_contra h6
        have h7 : v ∈ U := ((supp_iff K).1 hy _ h6).1 (mem_insert_self v _)
        exact (mem_sdiff.1 hv).2 (mem_sdiff.2 ⟨h7, hvs⟩)
      rw [this, mul_zero]
    rw [LinearMap.comp_apply, bd_single_one, bdFace, map_sum]
    have h6 : ∀ v ∈ s, g (sgn K s v • single (s.erase v) 1) =
        starSign K U s * (sgn K (insert v (U \ s)) v * y (insert v (U \ s))) := by
      intro v hv
      have h7 : U \ s.erase v = insert v (U \ s) := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase, not_and]
        have : x = v → x ∈ U := fun h => h ▸ hsU hv
        tauto
      rw [map_smul, hg, h7, smul_eq_mul]
      linear_combination (y (insert v (U \ s))) * starSign_erase K hsU hv
    rw [Finset.sum_congr rfl h6, ← Finset.mul_sum, ← h5, h4, ← mul_assoc, starSign_mul_self,
      one_mul]
  exact hfz (by rw [key, hbz, map_zero])

/-- **Combinatorial Alexander duality**, for vanishing over a field. Let `X` be a complex on the
finite set `U`, and let `m + n + 1 = |U|`. The cycles with `m` vertices of the Alexander dual of `X`
on `U` bound if and only if the cycles of `X` with `n` vertices bound. The isomorphism of homology
and cohomology over a commutative ring is `TopComb.SetChain.alexanderDualityEquiv`; here the ground
set is arbitrary, and the degree `-1` is included. -/
theorem acyc_dualOn_iff [Fintype α] {U : Finset α} {X : Set (Finset α)}
    (hU : ∀ s ∈ X, s ⊆ U) {m n : ℕ} (hmn : m + n + 1 = #U) :
    Acyc K (dualOn U X) m ↔ Acyc K X n := by
  refine ⟨fun h => ?_, fun h => acyc_dualOn_of_acyc K hmn h hU⟩
  have := acyc_dualOn_of_acyc K (by omega : n + m + 1 = #U) h
    fun s hs => hs.1
  rwa [dualOn_dualOn hU] at this

/-- **Combinatorial Alexander duality**, for vanishing over a field: for a complex `X` on the finite
set `U` and `i + j + 3 = |U|`, `H̃ᵢ` of the Alexander dual vanishes if and only if `H̃ⱼ(X)`
vanishes. -/
theorem hZero_dualOn_iff [Fintype α] {U : Finset α} {X : Set (Finset α)}
    (hU : ∀ s ∈ X, s ⊆ U) {i j : ℕ} (hij : i + j + 3 = #U) :
    HZero K (dualOn U X) i ↔ HZero K X j :=
  acyc_dualOn_iff K hU (by omega)

/-- The Alexander dual of a `d`-Leray complex `X` on `U`: for a face `σ` of `X`, the cycles with `m`
vertices bound in the subcomplex of the dual induced on `U ∖ σ` for all `m` with
`m + d + 2 ≤ |U ∖ σ|`. -/
theorem acyc_induced_dualOn [Fintype α] {U : Finset α} {X : Set (Finset α)} (hX : IsLowerSet X)
    (hU : ∀ s ∈ X, s ⊆ U) {d : ℕ} (hd : IsLeray K d X) {σ : Finset α} (hσ : σ ∈ X) {m : ℕ}
    (hm : m + d + 2 ≤ #(U \ σ)) : Acyc K {s | s ∈ dualOn U X ∧ s ⊆ U \ σ} m := by
  rw [← dualOn_link (hU σ hσ)]
  obtain ⟨n, hn⟩ : ∃ n, m + (n + 1) + 1 = #(U \ σ) := ⟨#(U \ σ) - m - 2, by omega⟩
  refine (acyc_dualOn_iff K (fun s hs => ?_) hn).2
    ((hd.link hX σ).hZero (by omega))
  exact subset_sdiff.2 ⟨(subset_union_left).trans (hU _ hs.2), hs.1⟩

end TopComb.Leray
