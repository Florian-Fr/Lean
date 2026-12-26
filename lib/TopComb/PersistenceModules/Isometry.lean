module

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import TopComb.PersistenceModules.BarOrder
public import TopComb.PersistenceModules.Decomposition

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Algebraic stability and the isometry theorem

Let `V` and `W` be pointwise finite-dimensional persistence modules over a field, indexed by the
real line, with barcodes `I` and `J`.

* `exists_isBarMatching_of_interleaving`, the **algebraic stability theorem**: if `V` and `W` are
  `δ`-interleaved, then there is a `δ`-matching of `I` and `J`.
* `interleavingOfBarMatching`: conversely, a `δ`-matching defines a `δ`-interleaving. This holds
  without finiteness assumptions.
* `interleavingDist_eq_bottleneckDist`, the **isometry theorem**: the interleaving distance of `V`
  and `W` is the bottleneck distance of their barcodes.

The bars may be open, closed, half-open or unbounded, and there may be infinitely many. Algebraic
stability is a theorem of F. Chazal, D. Cohen-Steiner, M. Glisse, L. J. Guibas and S. Y. Oudot
(2009); see also U. Bauer and M. Lesnick, *Induced matchings and the algebraic stability of
persistence barcodes*, arXiv:1311.3681. The proof here follows H. B. Bjerkevik, *On the stability of
interval decomposable persistence modules*, arXiv:1609.02086: with respect to the bases given by the
bars, an interleaving is a pair of matrices, and the condition of Hall's marriage theorem follows
from the ranks of these matrices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set PaperLib.CategoryTheory
open scoped Classical NNReal ENNReal

universe u v

namespace TopComb.PersistenceModules

variable {k : Type u} [Field k] {A B : Type*} {V W : ℝ ⥤ ModuleCat.{v} k} {I : A → Set ℝ}
  {J : B → Set ℝ} {δ : ℝ}

section Entries

/-- A family of linear maps `V_t → W_{t + δ}` that commutes with the structure maps. -/
structure ShiftHom (V W : ℝ ⥤ ModuleCat.{v} k) (δ : ℝ) where
  /-- The linear map `V_t → W_{t + δ}`. -/
  app (t : ℝ) : V.obj t →ₗ[k] W.obj (t + δ)
  app_structureMap {s t : ℝ} (h : s ≤ t) (x : V.obj s) :
    app t (structureMap V h x) = structureMap W (add_le_add_left h δ) (app s x)

/-- The forward maps of an interleaving. -/
def shiftHomOfInterleaving {hδ : 0 ≤ δ} (F : Interleaving V W hδ) : ShiftHom V W δ where
  app t := (F.φ t).hom
  app_structureMap h x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.naturality_φ h)) x

variable (f : ShiftHom V W δ) (D : IntervalDecomposition V I) (E : IntervalDecomposition W J)

/-- The matrix entry of a shifted morphism at the bars `a` and `b`. -/
def entry (a : A) (b : B) : k :=
  if h : ∃ t, t ∈ I a ∧ t + δ ∈ J b then
    E.coord (h.choose + δ) b (f.app h.choose (D.gen h.choose a))
  else 0

theorem coord_app_gen_eq {s t : ℝ} (hst : s ≤ t) {a : A} {b : B} (hs : s ∈ I a)
    (ht' : t + δ ∈ J b) :
    E.coord (t + δ) b (f.app t (D.gen t a)) = E.coord (s + δ) b (f.app s (D.gen s a)) := by
  rw [← D.structureMap_gen hst hs, f.app_structureMap, E.coord_structureMap _ ht']

theorem coord_app_gen {t : ℝ} {a : A} {b : B} (ht : t ∈ I a) (ht' : t + δ ∈ J b) :
    E.coord (t + δ) b (f.app t (D.gen t a)) = entry f D E a b := by
  have h : ∃ t, t ∈ I a ∧ t + δ ∈ J b := ⟨t, ht, ht'⟩
  rw [entry, dite_eq_left h]
  rcases le_total t h.choose with h1 | h1
  · exact (coord_app_gen_eq f D E h1 ht h.choose_spec.2).symm
  · exact coord_app_gen_eq f D E h1 h.choose_spec.1 ht'

/-- If the entry at `a` and `b` is not zero, then the bar `b` begins and ends at most `δ` after the
bar `a`. -/
theorem shifts_of_entry_ne_zero {a : A} {b : B} (h : entry f D E a b ≠ 0) :
    Shifts δ (I a) (J b) := by
  have hex : ∃ t, t ∈ I a ∧ t + δ ∈ J b := by
    by_contra h'
    exact h (dite_eq_right h')
  obtain ⟨t, ht, ht'⟩ := hex
  rw [← coord_app_gen f D E ht ht'] at h
  constructor
  · intro s hs
    rcases le_total t s with hts | hst
    · exact ⟨t + δ, ht', by linarith⟩
    · rw [coord_app_gen_eq f D E hst hs ht'] at h
      exact ⟨s + δ, E.mem_of_coord_ne_zero h, le_rfl⟩
  · intro r hr
    rcases le_total r (t + δ) with hrt | htr
    · exact ⟨t, ht, hrt⟩
    · refine ⟨r - δ, ?_, by linarith⟩
      by_contra hra
      have h1 : t ≤ r - δ := by linarith
      have hr' : r - δ + δ ∈ J b := by rwa [sub_add_cancel]
      rw [← coord_app_gen_eq f D E h1 ht hr', D.gen_of_notMem hra, map_zero, map_zero] at h
      exact h rfl

end Entries

section Hall

variable {hδ : 0 ≤ δ} (F : Interleaving V W hδ) (D : IntervalDecomposition V I)
  (E : IntervalDecomposition W J)

/-- The matrix entries of the forward maps of an interleaving. -/
def fwd (a : A) (b : B) : k := entry (shiftHomOfInterleaving F) D E a b

/-- The matrix entries of the backward maps of an interleaving. -/
def bwd (b : B) (a : A) : k := entry (shiftHomOfInterleaving F.symm) E D b a

variable [IsPointwiseFinite W]

/-- The product of the two matrices at two bars `a` and `a'` that are not short, if the key of `a`
is at most the key of `a'`: the sum over any finite set of bars that contains all bars close to `a`
or `a'` is `1` if `a = a'` and `0` otherwise. -/
theorem sum_fwd_mul_bwd {a a' : A} (ha : ¬ IsShort δ (I a)) (ha' : ¬ IsShort δ (I a'))
    (hle : barKey (I a) ≤ barKey (I a')) (M : Finset B)
    (hM : ∀ b, IsClose δ (I a) (J b) ∨ IsClose δ (J b) (I a') → b ∈ M) :
    ∑ b ∈ M, fwd F D E a b * bwd F D E b a' = if a = a' then 1 else 0 := by
  have hIne : (I a).Nonempty := by
    by_contra h
    exact ha fun t ht ↦ absurd ⟨t, ht⟩ h
  have hIne' : (I a').Nonempty := by
    by_contra h
    exact ha' fun t ht ↦ absurd ⟨t, ht⟩ h
  by_cases hex : ∃ t ∈ I a, t + δ + δ ∈ I a'
  swap
  · have hne : a ≠ a' := by
      rintro rfl
      exact ha fun t ht ht' ↦ hex ⟨t, ht, ht'⟩
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_contra h
    have h1 := shifts_of_entry_ne_zero _ D E (left_ne_zero_of_mul h)
    have h2 := shifts_of_entry_ne_zero _ E D (right_ne_zero_of_mul h)
    exact hex (exists_mem_add_mem (D.ordConnected a') ha ha' (h1.trans h2) hle)
  obtain ⟨t, ht, ht'⟩ := hex
  -- the composite sends the basis vector of `a` at `t` to the basis vector of `a` at `t + 2δ`
  have hcomp : (F.ψ (t + δ)).hom ((F.φ t).hom (D.gen t a)) = D.gen (t + δ + δ) a := by
    rw [← D.structureMap_gen (show t ≤ t + δ + δ by linarith) ht]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.φ_ψ t)) (D.gen t a)
  let T : Finset B := (E.finite_bars (t + δ)).toFinset
  have hT {b : B} : b ∈ T ↔ t + δ ∈ J b := by simp [T]
  -- expansion in the basis of `W_{t + δ}`
  have hexp : (F.φ t).hom (D.gen t a) = ∑ b ∈ T, fwd F D E a b • E.gen (t + δ) b := by
    refine E.ext_coord fun b ↦ ?_
    rw [map_sum]
    by_cases hb : t + δ ∈ J b
    · rw [Finset.sum_eq_single b]
      · rw [map_smul, E.coord_gen_self hb, smul_eq_mul, mul_one]
        exact coord_app_gen (shiftHomOfInterleaving F) D E ht hb
      · intro b' _ hbb
        rw [map_smul, E.coord_gen_of_ne _ hbb, smul_zero]
      · exact fun h ↦ absurd (hT.2 hb) h
    · rw [E.coord_of_notMem hb]
      simp
  have hsum : ∑ b ∈ T, fwd F D E a b * bwd F D E b a' = if a = a' then 1 else 0 := by
    have h1 := congrArg (D.coord (t + δ + δ) a') hcomp
    rw [hexp, map_sum, map_sum] at h1
    have h2 : D.coord (t + δ + δ) a' (D.gen (t + δ + δ) a) = if a = a' then 1 else 0 := by
      by_cases h : a = a'
      · subst h
        rw [D.coord_gen_self ht', ite_eq_left rfl]
      · rw [D.coord_gen_of_ne _ h, ite_eq_right h]
    rw [← h2, ← h1]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul]
    exact congrArg _ (coord_app_gen (shiftHomOfInterleaving F.symm) E D (hT.1 hb) ht').symm
  -- both sums are equal to the sum over the union
  rw [← hsum]
  have h1 : ∑ b ∈ M, fwd F D E a b * bwd F D E b a' =
      ∑ b ∈ M ∪ T, fwd F D E a b * bwd F D E b a' := by
    refine Finset.sum_subset Finset.subset_union_left fun b _ hb ↦ ?_
    by_contra h
    have h1 := shifts_of_entry_ne_zero _ D E (left_ne_zero_of_mul h)
    have h2 := shifts_of_entry_ne_zero _ E D (right_ne_zero_of_mul h)
    obtain ⟨s, hs⟩ := hIne
    exact hb (hM b (isClose_or_isClose hδ (D.ordConnected a) (E.ordConnected b)
      (D.ordConnected a') ⟨s, hs⟩ ((h1.1 s hs).imp fun _ h ↦ h.1) hIne' h1 h2 hle))
  have h2 : ∑ b ∈ T, fwd F D E a b * bwd F D E b a' =
      ∑ b ∈ M ∪ T, fwd F D E a b * bwd F D E b a' := by
    refine Finset.sum_subset Finset.subset_union_right fun b _ hb ↦ ?_
    by_contra h
    have h1 := shifts_of_entry_ne_zero _ D E (left_ne_zero_of_mul h)
    have h2 := shifts_of_entry_ne_zero _ E D (right_ne_zero_of_mul h)
    obtain ⟨x, hx, hxt⟩ := h1.1 t ht
    obtain ⟨y, hy, hty⟩ := h2.2 _ ht'
    exact hb (hT.2 ((E.ordConnected b).out hx hy ⟨hxt, by linarith⟩))
  rw [h1, h2]

omit [IsPointwiseFinite W] in
/-- Linear algebra behind the condition of Hall's theorem: if the product of an `S × M` matrix and
an `M × S` matrix is unitriangular with respect to a preorder of `S`, then `S` has at most as many
elements as `M`. -/
theorem card_le_card_of_sum_mul {L : Type*} [LinearOrder L] (key : A → L) (S : Finset A)
    (M : Finset B) (f : A → B → k) (g : B → A → k)
    (h : ∀ a ∈ S, ∀ a' ∈ S, key a ≤ key a' → ∑ b ∈ M, f a b * g b a' = if a = a' then 1 else 0) :
    S.card ≤ M.card := by
  have hli : LinearIndependent k fun (a : S) (b : M) ↦ f a b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨a', ha', hmax⟩ := (Finset.univ.filter fun a : S ↦ c a ≠ 0).exists_maximalFor
      (fun a : S ↦ key a) ⟨a₀, by simpa using ha₀⟩
    have hca' : c a' ≠ 0 := by simpa using ha'
    have h1 : ∑ a : S, c a * ∑ b ∈ M, f a b * g b a' = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have h2 := congrFun hc ⟨b, hb⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, h2, zero_mul]
    rw [Finset.sum_eq_single a'] at h1
    · rw [h _ a'.2 _ a'.2 le_rfl, ite_eq_left rfl, mul_one] at h1
      exact hca' h1
    · intro a _ haa
      by_cases hca : c a = 0
      · rw [hca, zero_mul]
      have hle : key a ≤ key a' := by
        by_contra hlt
        exact hlt (hmax (by simpa using hca) (not_le.1 hlt).le)
      rw [h a a.2 a' a'.2 hle, ite_eq_right fun h ↦ haa (Subtype.ext h), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have := hli.fintype_card_le_finrank
  simpa using this

include F D E in
/-- The bars of `V` that are not `δ`-short can be matched injectively with `δ`-close bars of `W`. -/
theorem exists_injective_isClose :
    ∃ g : {a // ¬ IsShort δ (I a)} → B, Function.Injective g ∧
      ∀ a, IsClose δ (I a.1) (J (g a)) := by
  have hfin (a : {a // ¬ IsShort δ (I a)}) : {b | IsClose δ (I a.1) (J b)}.Finite := by
    have ha := a.2
    simp only [IsShort] at ha
    push Not at ha
    obtain ⟨t, ht, ht'⟩ := ha
    exact (E.finite_bars (t + δ)).subset fun b hb ↦
      hb.mem_of_mem (E.ordConnected b) ht ht' le_rfl le_rfl
  have hhall := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun a : {a // ¬ IsShort δ (I a)} ↦ (hfin a).toFinset).1 fun S ↦ ?_
  · obtain ⟨g, hg, hg'⟩ := hhall
    exact ⟨g, hg, fun a ↦ by simpa using hg' a⟩
  · refine card_le_card_of_sum_mul (fun a ↦ barKey (I a.1)) S _ (fun a b ↦ fwd F D E a.1 b)
      (fun b a ↦ bwd F D E b a.1) fun a ha a' ha' hle ↦ ?_
    rw [sum_fwd_mul_bwd F D E a.2 a'.2 hle _ fun b hb ↦ ?_]
    · simp only [Subtype.ext_iff]
    · rw [Finset.mem_biUnion]
      rcases hb with hb | hb
      · exact ⟨a, ha, by simpa using hb⟩
      · exact ⟨a', ha', by simpa using hb.symm⟩

end Hall

section Theorems

variable [IsPointwiseFinite V] [IsPointwiseFinite W]

/-- **Algebraic stability theorem.** If two pointwise finite-dimensional persistence modules over
the real line are `δ`-interleaved, then there is a `δ`-matching of their barcodes. F. Chazal,
D. Cohen-Steiner, M. Glisse, L. J. Guibas and S. Y. Oudot, *Proximity of persistence modules and
their diagrams* (2009); the proof follows H. B. Bjerkevik, arXiv:1609.02086. -/
theorem exists_isBarMatching_of_interleaving {hδ : 0 ≤ δ} (F : Interleaving V W hδ)
    (D : IntervalDecomposition V I) (E : IntervalDecomposition W J) :
    ∃ m : A ≃. B, IsBarMatching δ I J m := by
  obtain ⟨f, hf, hf'⟩ := exists_injective_isClose F D E
  obtain ⟨g, hg, hg'⟩ := exists_injective_isClose F.symm E D
  obtain ⟨m, h1, h2, h3⟩ := exists_pequiv_of_injective (R := fun a b ↦ IsClose δ (I a) (J b))
    f hf hf' g hg fun b ↦ (hg' b).symm
  refine ⟨m, fun h ↦ h1 _ _ h, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_contra h
    obtain ⟨b, hb⟩ := h2 a h
    exact ha b hb
  · by_contra h
    obtain ⟨a, ha⟩ := h3 b h
    exact hb a ha

end Theorems

section Converse

/-- The linear maps `V_t → W_{t + δ}` defined by a partial matching: the basis vector of a bar is
sent to the basis vector of the matched bar. -/
def matchingMap (D : IntervalDecomposition V I) (E : IntervalDecomposition W J) (δ : ℝ)
    (m : A ≃. B) (t : ℝ) : V.obj t →ₗ[k] W.obj (t + δ) :=
  (D.basis t).constr k fun a ↦ if h : ∃ b, b ∈ m a.1 then E.gen (t + δ) h.choose else 0

variable {D : IntervalDecomposition V I} {E : IntervalDecomposition W J} {m : A ≃. B}

theorem matchingMap_gen_of_mem {t : ℝ} {a : A} {b : B} (ht : t ∈ I a) (hb : b ∈ m a) :
    matchingMap D E δ m t (D.gen t a) = E.gen (t + δ) b := by
  have h : ∃ b, b ∈ m a := ⟨b, hb⟩
  rw [D.gen_of_mem ht, matchingMap, Basis.constr_basis, dite_eq_left h,
    Option.mem_unique h.choose_spec hb]

theorem matchingMap_gen_of_notMem {t : ℝ} {a : A} (ht : t ∈ I a) (hb : ∀ b, b ∉ m a) :
    matchingMap D E δ m t (D.gen t a) = 0 := by
  rw [D.gen_of_mem ht, matchingMap, Basis.constr_basis, dite_eq_right fun ⟨b, h⟩ ↦ hb b h]

theorem matchingMap_structureMap (hm : IsBarMatching δ I J m) {s t : ℝ} (h : s ≤ t)
    (x : V.obj s) : matchingMap D E δ m t (structureMap V h x) =
      structureMap W (add_le_add_left h δ) (matchingMap D E δ m s x) := by
  refine LinearMap.congr_fun (f := matchingMap D E δ m t ∘ₗ structureMap V h)
    (g := structureMap W (add_le_add_left h δ) ∘ₗ matchingMap D E δ m s)
    (D.hom_ext_gen fun a hs ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D.structureMap_gen h hs]
  by_cases hb : ∃ b, b ∈ m a
  swap
  · push Not at hb
    rw [matchingMap_gen_of_notMem hs hb, map_zero]
    by_cases ht : t ∈ I a
    · exact matchingMap_gen_of_notMem ht hb
    · rw [D.gen_of_notMem ht, map_zero]
  obtain ⟨b, hb⟩ := hb
  have hc := hm.isClose hb
  rw [matchingMap_gen_of_mem hs hb]
  obtain ⟨y, hy, hys⟩ := hc.1 s hs
  rw [abs_le] at hys
  by_cases ht : t ∈ I a
  · rw [matchingMap_gen_of_mem ht hb]
    by_cases hsJ : s + δ ∈ J b
    · rw [E.structureMap_gen _ hsJ]
    · rw [E.gen_of_notMem hsJ, map_zero, E.gen_of_notMem fun htJ ↦ hsJ
        ((E.ordConnected b).out hy htJ ⟨by linarith, by linarith⟩)]
  · rw [D.gen_of_notMem ht, map_zero]
    have htJ : t + δ ∉ J b := fun htJ ↦ by
      obtain ⟨r, hr, hrt⟩ := hc.2 _ htJ
      rw [abs_le] at hrt
      exact ht ((D.ordConnected a).out hs hr ⟨h, by linarith⟩)
    by_cases hsJ : s + δ ∈ J b
    · rw [E.structureMap_gen _ hsJ, E.gen_of_notMem htJ]
    · rw [E.gen_of_notMem hsJ, map_zero]

theorem matchingMap_matchingMap (hδ : 0 ≤ δ) (hm : IsBarMatching δ I J m) (t : ℝ) (x : V.obj t) :
    matchingMap E D δ m.symm (t + δ) (matchingMap D E δ m t x) =
      structureMap V (show t ≤ t + δ + δ by linarith) x := by
  refine LinearMap.congr_fun (f := matchingMap E D δ m.symm (t + δ) ∘ₗ matchingMap D E δ m t)
    (D.hom_ext_gen fun a ht ↦ ?_) x
  rw [LinearMap.comp_apply, D.structureMap_gen _ ht]
  by_cases hb : ∃ b, b ∈ m a
  · obtain ⟨b, hb⟩ := hb
    rw [matchingMap_gen_of_mem ht hb]
    by_cases htJ : t + δ ∈ J b
    · exact matchingMap_gen_of_mem htJ (m.mem_iff_mem.2 hb)
    · rw [E.gen_of_notMem htJ, map_zero, D.gen_of_notMem fun ht' ↦ htJ
        ((hm.isClose hb).mem_of_mem (E.ordConnected b) ht ht' le_rfl le_rfl)]
  · push Not at hb
    rw [matchingMap_gen_of_notMem ht hb, map_zero,
      D.gen_of_notMem (hm.isShort_left a hb t ht)]

/-- **A matching defines an interleaving**: if two persistence modules over the real line have
interval decompositions and there is a `δ`-matching of their barcodes, then they are
`δ`-interleaved. -/
def interleavingOfBarMatching (hδ : 0 ≤ δ) (D : IntervalDecomposition V I)
    (E : IntervalDecomposition W J) (hm : IsBarMatching δ I J m) : Interleaving V W hδ where
  φ t := ModuleCat.ofHom (matchingMap D E δ m t)
  ψ t := ModuleCat.ofHom (matchingMap E D δ m.symm t)
  naturality_φ h := ModuleCat.hom_ext (LinearMap.ext (matchingMap_structureMap hm h))
  naturality_ψ h := ModuleCat.hom_ext (LinearMap.ext (matchingMap_structureMap hm.symm h))
  φ_ψ t := ModuleCat.hom_ext (LinearMap.ext (matchingMap_matchingMap hδ hm t))
  ψ_φ t := ModuleCat.hom_ext (LinearMap.ext (matchingMap_matchingMap hδ hm.symm t))

end Converse

section Isometry

/-- The inclusion of the nonnegative real numbers, as the ray of shifts of the real line. -/
def realShiftRay : ℝ≥0 →+ ℝ where
  toFun δ := δ
  map_zero' := rfl
  map_add' _ _ := rfl

theorem monotone_realShiftRay : Monotone realShiftRay := fun _ _ h ↦ NNReal.coe_le_coe.2 h

/-- The interleaving distance of two persistence modules over the real line. -/
abbrev realInterleavingDist (V W : ℝ ⥤ ModuleCat.{v} k) : ℝ≥0∞ :=
  interleavingDist realShiftRay monotone_realShiftRay V W

variable [IsPointwiseFinite V] [IsPointwiseFinite W]

/-- Two pointwise finite-dimensional persistence modules over the real line are `δ`-interleaved if
and only if there is a `δ`-matching of their barcodes. -/
theorem nonempty_interleaving_iff (hδ : 0 ≤ δ) (D : IntervalDecomposition V I)
    (E : IntervalDecomposition W J) :
    Nonempty (Interleaving V W hδ) ↔ ∃ m : A ≃. B, IsBarMatching δ I J m :=
  ⟨fun ⟨F⟩ ↦ exists_isBarMatching_of_interleaving F D E,
    fun ⟨_, hm⟩ ↦ ⟨interleavingOfBarMatching hδ D E hm⟩⟩

/-- **Isometry theorem.** The interleaving distance of two pointwise finite-dimensional persistence
modules over the real line is the bottleneck distance of their barcodes. M. Lesnick, *The theory of
the interleaving distance on multidimensional persistence modules* (2015), and F. Chazal,
V. de Silva, M. Glisse and S. Oudot, *The structure and stability of persistence modules*
(arXiv:1207.3674). -/
theorem interleavingDist_eq_bottleneckDist (D : IntervalDecomposition V I)
    (E : IntervalDecomposition W J) : realInterleavingDist V W = bottleneckDist I J := by
  rw [realInterleavingDist, interleavingDist_def, bottleneckDist]
  refine congrArg sInf (congrArg _ (Set.ext fun δ ↦ ?_))
  exact nonempty_interleaving_iff δ.2 D E

/-- The isometry theorem for the canonical barcodes. -/
theorem interleavingDist_eq_bottleneckDist_barcode (V W : ℝ ⥤ ModuleCat.{v} k)
    [IsPointwiseFinite V] [IsPointwiseFinite W] :
    realInterleavingDist V W = bottleneckDist (barcode V) (barcode W) :=
  interleavingDist_eq_bottleneckDist (intervalDecomposition V) (intervalDecomposition W)

/-- **Algebraic stability**, as an inequality: a `δ`-interleaving bounds the bottleneck distance of
the barcodes by `δ`. -/
theorem bottleneckDist_le_of_interleaving {δ : ℝ≥0} (F : Interleaving V W δ.2)
    (D : IntervalDecomposition V I) (E : IntervalDecomposition W J) : bottleneckDist I J ≤ δ :=
  (exists_isBarMatching_of_interleaving F D E).elim fun _ hm ↦ bottleneckDist_le hm

end Isometry

end TopComb.PersistenceModules
