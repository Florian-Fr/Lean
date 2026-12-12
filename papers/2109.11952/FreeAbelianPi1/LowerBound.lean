module

public import FreeAbelianPi1.Hypergraph
public import FreeAbelianPi1.Presentation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Cast

/-!
# The lower bound (Theorems 3.20, 3.21, 1.1(b))

Theorem 3.20: a 3-presentation `⟨S | R⟩ ≅ ℤⁿ` has `|S| = Ω(n^{3/2})`; Theorem 3.21 and
Theorem 1.1(b): a simplicial complex with `π₁ ≅ ℤⁿ` has `Ω(n^{3/4})` vertices.

The proof here counts dimensions in the space of Epstein's bound
(`TopComb.choose_two_add_card_le_card_add`), for every 3-presentation, instead of reducing to a
3-presentation with `|S|` minimal (Lemma 3.10) and applying the transformations of Lemmas 3.15
and 3.16. A relator `r` is sent to `relVec r = (ab r, θ(r))` in `ℚ^S × ℚ^{C(n, 2)}`, where `θ` is
the central coordinate of the free nilpotent group of class two; the span `W` of these vectors
contains `ker M × ℚ^{C(n, 2)}` (`TopComb.exists_presLin`). Two observations replace the
reductions of the paper:

* after a linear change of coordinates (`twist`), the central part of a relator `r` lies in the
  span `Λ²(U_r)` of the values `β(x, y) − β(y, x)`, `x, y ∈ U_r`, where `U_r` is the span of the
  vectors `φ(g)` of the generators of its normal form (`twist_relVec_mem`), and `dim Λ²(U) ≤
  C(dim U, 2)` (`finrank_altSpan_le`);
* collinear generators are identified by projecting `ℚ^S` to `ℚ^F`, where `F` is a set of
  representatives of the lines `ℚ·φ(g)`, `φ(g) ≠ 0` (`lineRep`, `lineProj`).

The twisted image of a relator with `dim U_r ≤ 1` is `0` (`twist_relVec_eq_zero`), so a basis of
the span of the twisted images consists of images of relators with `dim U_r = 2`; the lines of
such a relator are three lines in a plane (`edge_spec`). These triples form a planar hypergraph on
`F`: the basis vectors whose triple lies in a set `L ⊆ F` spanning a plane are independent in a
space of dimension at most `|L| − 2 + 1` (`box`). Theorem 3.19 (`theorem_3_19_le`) with
`λ = 26|F| / n` gives `F' ⊆ F` of dimension `d ≤ n / 2` that misses at most `26|F|² / n` triples,
and counting dimensions gives `C(n, 2) ≤ 26|F|² / n + C(d, 2)` (`exists_choose_two_le`).

## Main results

* `FreeAbelianPi1.ThreePres.theorem_3_20`: `n (C(n, 2) − C(⌊n/2⌋, 2)) ≤ 26 |S|²`, hence
  `3n³ ≤ 208 |S|² + 4n²` (`ThreePres.theorem_3_20'`).
* `FreeAbelianPi1.theorem_3_21`: `3n³ ≤ 52 k⁴ + 4n²` for a complex on `k` vertices.
* `FreeAbelianPi1.theorem_1_1_b`: `n³ ≤ 26 k⁴`, Theorem 1.1(b).
-/

@[expose] public section

namespace FreeAbelianPi1

open TopComb Module Submodule

/-! ### The alternating part -/

section Alt

variable {n : ℕ}

/-- `β(x, y) − β(y, x)`, the central coordinate of a commutator. -/
def altForm (x y : Fin n → ℚ) : LtPair n → ℚ := heisCocycle x y - heisCocycle y x

/-- `altForm` as a bilinear map. -/
def altBil : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) →ₗ[ℚ] (LtPair n → ℚ) :=
  LinearMap.mk₂ ℚ altForm
    (fun x x' y => by funext p; simp only [altForm, heisCocycle, Pi.add_apply, Pi.sub_apply]; ring)
    (fun c x y => by
      funext p; simp only [altForm, heisCocycle, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
    (fun x y y' => by funext p; simp only [altForm, heisCocycle, Pi.add_apply, Pi.sub_apply]; ring)
    (fun c x y => by
      funext p; simp only [altForm, heisCocycle, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)

theorem altBil_apply (x y : Fin n → ℚ) : altBil x y = altForm x y := rfl

theorem altForm_self (x : Fin n → ℚ) : altForm x x = 0 := sub_self _

theorem altForm_swap (x y : Fin n → ℚ) : altForm y x = -altForm x y := by
  simp [altForm]

/-- `Λ²(U)`: the span of the values `β(x, y) − β(y, x)`, `x, y ∈ U`. -/
def altSpan (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℚ (LtPair n → ℚ) :=
  span ℚ {z | ∃ x ∈ U, ∃ y ∈ U, altForm x y = z}

theorem altForm_mem_altSpan {U : Submodule ℚ (Fin n → ℚ)} {x y : Fin n → ℚ} (hx : x ∈ U)
    (hy : y ∈ U) : altForm x y ∈ altSpan U :=
  subset_span ⟨x, hx, y, hy, rfl⟩

theorem altSpan_mono {U V : Submodule ℚ (Fin n → ℚ)} (h : U ≤ V) : altSpan U ≤ altSpan V :=
  span_mono fun _ ⟨x, hx, y, hy, e⟩ => ⟨x, h hx, y, h hy, e⟩

/-- `dim Λ²(U) ≤ C(dim U, 2)`. -/
theorem finrank_altSpan_le (U : Submodule ℚ (Fin n → ℚ)) :
    finrank ℚ (altSpan U) ≤ (finrank ℚ U).choose 2 := by
  classical
  set d := finrank ℚ U
  let b := Module.finBasis ℚ U
  let g : LtPair d → (LtPair n → ℚ) := fun p => altForm (b p.1.1 : Fin n → ℚ) (b p.1.2)
  have hb : ∀ i j, altForm (b i : Fin n → ℚ) (b j) ∈ span ℚ (Set.range g) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact subset_span ⟨⟨(i, j), h⟩, rfl⟩
    · rw [altForm_self]; exact zero_mem _
    · rw [altForm_swap]; exact neg_mem (subset_span ⟨⟨(j, i), h⟩, rfl⟩)
  have hle : altSpan U ≤ span ℚ (Set.range g) := by
    refine span_le.mpr ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    have ex : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Fin n → ℚ) := by
      have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at this
      simpa using this.symm
    have ey : y = ∑ j, (b.repr ⟨y, hy⟩ j) • (b j : Fin n → ℚ) := by
      have := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      rw [Submodule.coe_sum] at this
      simpa using this.symm
    rw [← altBil_apply, ex, ey]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_mem fun j _ => smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (hb i j))
  calc finrank ℚ (altSpan U) ≤ finrank ℚ (span ℚ (Set.range g)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (LtPair d) := finrank_range_le_card g
    _ = d.choose 2 := card_ltPair d

end Alt

/-! ### The central coordinate of a relator -/

namespace ThreePres

variable {n : ℕ} (P : ThreePres (Multiplicative (Fin n → ℤ)))

/-- The relators as elements of the free group. -/
def rels : Finset (FreeGroup P.S) := P.R.image Word3.toFreeGroup

theorem coe_rels : (P.rels : Set (FreeGroup P.S)) = Word3.toFreeGroup '' (P.R : Set _) := by
  simp [rels]

/-- The isomorphism `φ`, for the relators as elements of the free group. -/
noncomputable def φ₀ :
    PresentedGroup (P.rels : Set (FreeGroup P.S)) ≃* Multiplicative (Fin n → ℤ) :=
  P.coe_rels ▸ P.φ

/-- The vector `φ(g) ∈ ℚⁿ` of a generator. -/
noncomputable def qvec (g : P.S) : Fin n → ℚ := presVec P.rels P.φ₀ (FreeGroup.of g)

/-- `Q(y) = β(y, y) / 2`. -/
noncomputable def quad (y : Fin n → ℚ) : LtPair n → ℚ := (1 / 2 : ℚ) • heisCocycle y y

/-- The linear map `c ↦ ∑ c_g Q(φ(g))`. -/
noncomputable def psi : (P.S → ℚ) →ₗ[ℚ] (LtPair n → ℚ) :=
  ∑ g, (LinearMap.proj g : (P.S → ℚ) →ₗ[ℚ] ℚ).smulRight (quad (P.qvec g))

theorem psi_apply (c : P.S → ℚ) : P.psi c = ∑ g, c g • quad (P.qvec g) := by
  simp [psi, LinearMap.sum_apply]

theorem heisCocycle_add_add (x y : Fin n → ℚ) :
    heisCocycle (x + y) (x + y) =
      heisCocycle x x + heisCocycle y y + heisCocycle x y + heisCocycle y x := by
  funext p; simp only [heisCocycle, Pi.add_apply]; ring

/-- The central coordinate of a word in generators with vectors in `U`, up to `Λ²(U)`: it is
`Q(φ(x)) − ψ(ab x)`. -/
theorem central_mem (U : Submodule ℚ (Fin n → ℚ)) {x : FreeGroup P.S}
    (hx : x ∈ Subgroup.closure (FreeGroup.of '' {g | P.qvec g ∈ U})) :
    presVec P.rels P.φ₀ x ∈ U ∧
      (heisLift P.rels P.φ₀ x).a - quad (presVec P.rels P.φ₀ x) +
        P.psi (Multiplicative.toAdd (abVec x)) ∈ altSpan U := by
  classical
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨g, hg, rfl⟩ := hy
    refine ⟨hg, ?_⟩
    have h1 : (heisLift P.rels P.φ₀ (FreeGroup.of g)).a = 0 := by simp [heisLift]
    have h2 : Multiplicative.toAdd (abVec (FreeGroup.of g)) = Pi.single g 1 := by simp [abVec]
    have h3 : P.psi (Pi.single g 1) = quad (P.qvec g) := by
      rw [psi_apply]
      simp [Pi.single_apply]
    rw [h1, h2, h3, qvec, zero_sub, neg_add_cancel]
    exact zero_mem _
  | one =>
    refine ⟨by simp [presVec_one], ?_⟩
    have : (heisLift P.rels P.φ₀ 1).a = 0 := by simp
    have h0 : quad (0 : Fin n → ℚ) = 0 := by funext p; simp [quad, heisCocycle]
    rw [this, presVec_one, h0]
    simp
  | mul y z _ _ ihy ihz =>
    refine ⟨by rw [presVec_mul]; exact add_mem ihy.1 ihz.1, ?_⟩
    have e : (heisLift P.rels P.φ₀ (y * z)).a - quad (presVec P.rels P.φ₀ (y * z)) +
        P.psi (Multiplicative.toAdd (abVec (y * z))) =
        ((heisLift P.rels P.φ₀ y).a - quad (presVec P.rels P.φ₀ y) +
          P.psi (Multiplicative.toAdd (abVec y))) +
        ((heisLift P.rels P.φ₀ z).a - quad (presVec P.rels P.φ₀ z) +
          P.psi (Multiplicative.toAdd (abVec z))) +
        (1 / 2 : ℚ) • altForm (presVec P.rels P.φ₀ y) (presVec P.rels P.φ₀ z) := by
      rw [map_mul, Heis.mul_a, heisLift_x, heisLift_x, presVec_mul, map_mul, toAdd_mul, map_add]
      simp only [quad, heisCocycle_add_add, altForm]
      funext p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact add_mem (add_mem ihy.2 ihz.2) (smul_mem _ _ (altForm_mem_altSpan ihy.1 ihz.1))
  | inv y _ ihy =>
    refine ⟨by rw [presVec_inv]; exact neg_mem ihy.1, ?_⟩
    have e : (heisLift P.rels P.φ₀ y⁻¹).a - quad (presVec P.rels P.φ₀ y⁻¹) +
        P.psi (Multiplicative.toAdd (abVec y⁻¹)) =
        -((heisLift P.rels P.φ₀ y).a - quad (presVec P.rels P.φ₀ y) +
          P.psi (Multiplicative.toAdd (abVec y))) := by
      rw [map_inv, Heis.inv_a, heisLift_x, presVec_inv, map_inv, toAdd_inv, map_neg]
      funext p
      simp only [quad, heisCocycle, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul]
      ring
    rw [e]
    exact neg_mem ihy.2

end ThreePres

/-! ### Lines and planes -/

section Lines

variable {n : ℕ}

open Classical in
/-- A fixed nonzero vector of a subspace, or `0` if there is none. -/
noncomputable def lineOf (L : Submodule ℚ (Fin n → ℚ)) : Fin n → ℚ :=
  if h : ∃ x ∈ L, x ≠ 0 then h.choose else 0

/-- The representative of the line `ℚ·v`: a fixed nonzero vector of it, or `0` if `v = 0`. -/
noncomputable def lineRep (v : Fin n → ℚ) : Fin n → ℚ := lineOf (span ℚ {v})

theorem lineRep_mem (v : Fin n → ℚ) : lineRep v ∈ span ℚ {v} := by
  unfold lineRep lineOf
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_mem _

theorem lineRep_zero : lineRep (0 : Fin n → ℚ) = 0 := by
  simpa using lineRep_mem (0 : Fin n → ℚ)

theorem lineRep_ne_zero {v : Fin n → ℚ} (hv : v ≠ 0) : lineRep v ≠ 0 := by
  have h : ∃ x ∈ span ℚ {v}, x ≠ 0 := ⟨v, mem_span_singleton_self v, hv⟩
  unfold lineRep lineOf
  split_ifs
  exact h.choose_spec.2

theorem span_lineRep (v : Fin n → ℚ) : span ℚ {lineRep v} = span ℚ {v} := by
  by_cases hv : v = 0
  · subst hv; rw [lineRep_zero]
  obtain ⟨a, ha⟩ := mem_span_singleton.mp (lineRep_mem v)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact lineRep_ne_zero hv (by rw [← ha, zero_smul])
  rw [← ha, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha0)]

theorem mem_span_lineRep (v : Fin n → ℚ) : v ∈ span ℚ {lineRep v} := by
  rw [span_lineRep]; exact mem_span_singleton_self v

theorem lineRep_eq_of_span_eq {u v : Fin n → ℚ} (h : span ℚ {u} = span ℚ {v}) :
    lineRep u = lineRep v := by
  unfold lineRep; rw [h]

theorem finrank_span_singleton_le_one (b : Fin n → ℚ) : finrank ℚ (span ℚ {b}) ≤ 1 := by
  by_cases hb : b = 0
  · rw [hb, span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
  · rw [finrank_span_singleton hb]

theorem ne_zero_of_finrank_pair {a b : Fin n → ℚ} (h : finrank ℚ (span ℚ {a, b}) = 2) :
    a ≠ 0 := by
  rintro rfl
  have := finrank_span_singleton_le_one b
  rw [← span_insert_zero] at this
  omega

theorem lineRep_ne_of_finrank_pair {a b : Fin n → ℚ} (h : finrank ℚ (span ℚ {a, b}) = 2) :
    lineRep a ≠ lineRep b := by
  intro hab
  have hmem : a ∈ span ℚ {b} := by
    rw [← span_lineRep b, ← hab]; exact mem_span_lineRep a
  have := finrank_span_singleton_le_one b
  rw [← span_insert_eq_span hmem] at this
  omega

theorem exists_smul_of_finrank_le_one {U : Submodule ℚ (Fin n → ℚ)} (hU : finrank ℚ U ≤ 1)
    {u v : Fin n → ℚ} (hu : u ∈ U) (hv : v ∈ U) (hv0 : v ≠ 0) : ∃ c : ℚ, u = c • v := by
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hU
  obtain ⟨a, ha⟩ := hw ⟨u, hu⟩
  obtain ⟨b, hb⟩ := hw ⟨v, hv⟩
  have hu' : u = a • (w : Fin n → ℚ) := by
    have := congrArg Subtype.val ha; simpa using this.symm
  have hv' : v = b • (w : Fin n → ℚ) := by
    have := congrArg Subtype.val hb; simpa using this.symm
  have hb0 : b ≠ 0 := by
    rintro rfl; exact hv0 (by rw [hv', zero_smul])
  refine ⟨a / b, ?_⟩
  rw [hu', hv', smul_smul, div_mul_cancel₀ _ hb0]

/-- A linear dependency with nonzero coefficients: one vector can be dropped from the span. -/
theorem span_image_eq_erase {ι : Type*} [DecidableEq ι] {T : Finset ι} (v : ι → Fin n → ℚ)
    (c : ι → ℚ) (hc : ∀ i ∈ T, c i ≠ 0) (h : ∑ i ∈ T, c i • v i = 0) {i₀ : ι} (hi₀ : i₀ ∈ T) :
    span ℚ (v '' (T : Set ι)) = span ℚ (v '' ((T.erase i₀ : Finset ι) : Set ι)) := by
  refine le_antisymm (span_le.mpr ?_)
    (span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))))
  rintro _ ⟨i, hi, rfl⟩
  by_cases hii : i = i₀
  · subst hii
    rw [← Finset.add_sum_erase T _ hi] at h
    have e : v i = (c i)⁻¹ • -∑ j ∈ T.erase i, c j • v j := by
      rw [← eq_neg_of_add_eq_zero_left h, smul_smul, inv_mul_cancel₀ (hc i hi), one_smul]
    rw [e]
    exact smul_mem _ _ (neg_mem (sum_mem fun j hj => smul_mem _ _ (subset_span ⟨j, hj, rfl⟩)))
  · exact subset_span ⟨i, Finset.mem_erase.mpr ⟨hii, hi⟩, rfl⟩

theorem finrank_span_image_le {ι : Type*} [DecidableEq (Fin n → ℚ)] (v : ι → Fin n → ℚ)
    (T : Finset ι) : finrank ℚ (span ℚ (v '' (T : Set ι))) ≤ T.card := by
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

end Lines

/-! ### Words -/

section Words

variable {α : Type*}

theorem sylProd_mem_closure {A : Set α} {l : List (α × ℤ)} (h : ∀ p ∈ l, p.1 ∈ A) :
    sylProd l ∈ Subgroup.closure (FreeGroup.of '' A) := by
  induction l with
  | nil => exact one_mem _
  | cons p l ih =>
    rw [sylProd_cons]
    exact mul_mem
      (zpow_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ (h p (by simp)))) _)
      (ih fun q hq => h q (by simp [hq]))

variable [DecidableEq α]

theorem toAdd_abVec (x : FreeGroup α) (g : α) :
    Multiplicative.toAdd (abVec x) g = ((Multiplicative.toAdd (abZ x) g : ℤ) : ℚ) := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of s => by_cases h : g = s <;> simp [abVec, abZ, h]
  | inv_of s h => simp only [map_inv, toAdd_inv, Pi.neg_apply, h, Int.cast_neg]
  | mul x y hx hy => simp only [map_mul, toAdd_mul, Pi.add_apply, hx, hy, Int.cast_add]

theorem toAdd_abVec_toFreeGroup (r : Word3 α) (g : α) :
    Multiplicative.toAdd (abVec r.toFreeGroup) g = (r.expSum g : ℚ) := by
  rw [toAdd_abVec, Word3.toFreeGroup, abZ_sylProd]
  rfl

theorem expSum_eq_zero_of_notMem_supp {r : Word3 α} {g : α} (hg : g ∉ r.supp) :
    r.expSum g = 0 := by
  by_contra h
  refine hg (Finset.mem_filter.mpr ⟨?_, h⟩)
  by_contra h'
  exact h (expSum_eq_zero_of_notMem fun hm => h' (List.mem_toFinset.mpr hm))

theorem card_supp_le (r : Word3 α) : r.supp.card ≤ 3 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((List.toFinset_card_le _).trans (by rw [List.length_map]; exact r.len_le))

end Words

/-! ### The relators of a 3-presentation of `ℤⁿ` -/

namespace ThreePres

variable {n : ℕ} (P : ThreePres (Multiplicative (Fin n → ℤ)))

/-- The linear map `ℚ^S → ℚⁿ`, `e_g ↦ φ(g)`. -/
noncomputable def qlin : (P.S → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  ∑ g, (LinearMap.proj g : (P.S → ℚ) →ₗ[ℚ] ℚ).smulRight (P.qvec g)

theorem qlin_apply (c : P.S → ℚ) : P.qlin c = ∑ g, c g • P.qvec g := by
  simp [qlin, LinearMap.sum_apply]

theorem qlin_abVec (x : FreeGroup P.S) :
    P.qlin (Multiplicative.toAdd (abVec x)) = presVec P.rels P.φ₀ x := by
  induction x using FreeGroup.induction_on with
  | one => simp [presVec_one]
  | of s =>
    rw [qlin_apply]
    simp [abVec, Pi.single_apply, qvec]
  | inv_of s h => rw [map_inv, toAdd_inv, map_neg, h, presVec_inv]
  | mul x y hx hy => rw [map_mul, toAdd_mul, map_add, hx, hy, presVec_mul]

/-- `qlin` is onto, and the span `W` of the vectors of the relators contains
`ker qlin × ℚ^{C(n, 2)}`. -/
theorem range_qlin :
    LinearMap.range P.qlin = ⊤ ∧ (LinearMap.ker P.qlin).prod ⊤ ≤ relSpan P.rels P.φ₀ := by
  obtain ⟨M, hMab, hMtop, hker⟩ := exists_presLin P.rels P.φ₀
  have hM : M = P.qlin := by
    refine LinearMap.pi_ext fun g x => ?_
    have hs : (Pi.single g x : P.S → ℚ) =
        x • Multiplicative.toAdd (abVec (FreeGroup.of g)) := by
      funext h; by_cases hh : h = g <;> simp [abVec, hh]
    rw [hs, map_smul, map_smul, hMab, qlin_abVec]
  subst hM
  exact ⟨hMtop, hker⟩

theorem presVec_rel {r : Word3 P.S} (hr : r ∈ P.R) : presVec P.rels P.φ₀ r.toFreeGroup = 0 :=
  presVec_eq_zero_of_mem _ _
    (Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr)))

/-- The relation `∑_{g ∈ supp r} e_g(r) φ(g) = 0` of a relator. -/
theorem sum_supp_rel {r : Word3 P.S} (hr : r ∈ P.R) :
    ∑ g ∈ r.supp, (r.expSum g : ℚ) • P.qvec g = 0 := by
  have h := P.qlin_abVec r.toFreeGroup
  rw [P.presVec_rel hr, qlin_apply] at h
  rw [← h]
  simp only [toAdd_abVec_toFreeGroup]
  exact Finset.sum_subset (Finset.subset_univ _) fun g _ hg => by
    rw [expSum_eq_zero_of_notMem_supp hg, Int.cast_zero, zero_smul]

/-- `U_r`, the span of the vectors of the generators of the normal form of `r`. -/
noncomputable def planeOf (r : Word3 P.S) : Submodule ℚ (Fin n → ℚ) :=
  span ℚ (P.qvec '' (r.supp : Set P.S))

theorem planeOf_eq_erase {r : Word3 P.S} (hr : r ∈ P.R) {g : P.S} (hg : g ∈ r.supp) :
    P.planeOf r = span ℚ (P.qvec '' ((r.supp.erase g : Finset P.S) : Set P.S)) :=
  span_image_eq_erase P.qvec (fun g => (r.expSum g : ℚ))
    (fun _ hh => Int.cast_ne_zero.mpr (Finset.mem_filter.mp hh).2) (P.sum_supp_rel hr) hg

theorem finrank_planeOf_add_one_le {r : Word3 P.S} (hr : r ∈ P.R) (h : r.supp.Nonempty) :
    finrank ℚ (P.planeOf r) + 1 ≤ r.supp.card := by
  obtain ⟨g, hg⟩ := h
  rw [P.planeOf_eq_erase hr hg]
  have := finrank_span_image_le P.qvec (r.supp.erase g)
  rw [Finset.card_erase_of_mem hg] at this
  have := Finset.card_pos.mpr ⟨g, hg⟩
  omega

theorem finrank_planeOf_le {r : Word3 P.S} (hr : r ∈ P.R) : finrank ℚ (P.planeOf r) ≤ 2 := by
  rcases r.supp.eq_empty_or_nonempty with h | h
  · rw [planeOf, h, Finset.coe_empty, Set.image_empty, span_empty, finrank_bot]; omega
  · have := P.finrank_planeOf_add_one_le hr h
    have := card_supp_le r
    omega

theorem card_supp_eq_three {r : Word3 P.S} (hr : r ∈ P.R) (h2 : finrank ℚ (P.planeOf r) = 2) :
    r.supp.card = 3 := by
  rcases r.supp.eq_empty_or_nonempty with h | h
  · rw [planeOf, h, Finset.coe_empty, Set.image_empty, span_empty, finrank_bot] at h2
    omega
  · have := P.finrank_planeOf_add_one_le hr h
    have := card_supp_le r
    omega

theorem finrank_pair_of_mem {r : Word3 P.S} (hr : r ∈ P.R) (h2 : finrank ℚ (P.planeOf r) = 2)
    {g h : P.S} (hg : g ∈ r.supp) (hh : h ∈ r.supp) (hgh : g ≠ h) :
    finrank ℚ (span ℚ {P.qvec g, P.qvec h}) = 2 := by
  have h3 := P.card_supp_eq_three hr h2
  obtain ⟨i, hi, hig, hih⟩ : ∃ i ∈ r.supp, i ≠ g ∧ i ≠ h := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    have : r.supp ⊆ {g, h} := fun i hi => by
      by_cases hig : i = g
      · simp [hig]
      · simp [hc i hi hig]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  have he : r.supp.erase i = {g, h} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_erase.mpr ⟨Ne.symm hig, hg⟩
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_erase.mpr ⟨Ne.symm hih, hh⟩
    · rw [Finset.card_erase_of_mem hi, h3, Finset.card_pair hgh]
  rw [← h2, P.planeOf_eq_erase hr hi, he, Finset.coe_pair, Set.image_pair]

/-! #### Representatives of lines -/

/-- The set `F` of representatives of the lines `ℚ·φ(g)`, `φ(g) ≠ 0`. -/
noncomputable def lines : Finset (Fin n → ℚ) :=
  (Finset.univ.filter fun g => P.qvec g ≠ 0).image fun g => lineRep (P.qvec g)

theorem mem_lines {ℓ : Fin n → ℚ} :
    ℓ ∈ P.lines ↔ ∃ g, P.qvec g ≠ 0 ∧ lineRep (P.qvec g) = ℓ := by
  simp [lines]

theorem lineRep_mem_lines {g : P.S} (hg : P.qvec g ≠ 0) : lineRep (P.qvec g) ∈ P.lines :=
  P.mem_lines.mpr ⟨g, hg, rfl⟩

theorem ne_zero_of_mem_lines {ℓ : Fin n → ℚ} (h : ℓ ∈ P.lines) : ℓ ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := P.mem_lines.mp h
  exact lineRep_ne_zero hg

theorem eq_of_mem_lines {u v : Fin n → ℚ} (hu : u ∈ P.lines) (hv : v ∈ P.lines) (c : ℚ)
    (h : u = c • v) : u = v := by
  obtain ⟨g, hg, rfl⟩ := P.mem_lines.mp hu
  obtain ⟨g', hg', rfl⟩ := P.mem_lines.mp hv
  have hc : c ≠ 0 := by
    rintro rfl
    exact lineRep_ne_zero hg (by rw [h, zero_smul])
  apply lineRep_eq_of_span_eq
  rw [← span_lineRep (P.qvec g), h, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc),
    span_lineRep]

theorem card_lines_le : P.lines.card ≤ Fintype.card P.S :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- The coefficient `μ_g` with `φ(g) = μ_g ℓ_g`, `ℓ_g` the representative of the line of `φ(g)`. -/
noncomputable def coef (g : P.S) : ℚ :=
  (mem_span_singleton.mp (mem_span_lineRep (P.qvec g))).choose

theorem coef_smul (g : P.S) : P.coef g • lineRep (P.qvec g) = P.qvec g :=
  (mem_span_singleton.mp (mem_span_lineRep (P.qvec g))).choose_spec

/-- The projection `ℚ^S → ℚ^F`, `e_g ↦ μ_g e_{ℓ_g}`, identifying collinear generators. -/
noncomputable def lineProj : (P.S → ℚ) →ₗ[ℚ] (P.lines → ℚ) :=
  LinearMap.pi fun ℓ => ∑ g,
    (if lineRep (P.qvec g) = ℓ then P.coef g else 0) • (LinearMap.proj g : (P.S → ℚ) →ₗ[ℚ] ℚ)

theorem lineProj_apply (c : P.S → ℚ) (ℓ : P.lines) :
    P.lineProj c ℓ = ∑ g, (if lineRep (P.qvec g) = ℓ then P.coef g else 0) * c g := by
  rw [lineProj, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

/-- The map `ℚ^F → ℚⁿ`, `y ↦ ∑ y_ℓ ℓ`. -/
noncomputable def lineSum : (P.lines → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  ∑ ℓ : P.lines, (LinearMap.proj ℓ : (P.lines → ℚ) →ₗ[ℚ] ℚ).smulRight (ℓ : Fin n → ℚ)

theorem lineSum_apply (y : P.lines → ℚ) : P.lineSum y = ∑ ℓ, y ℓ • (ℓ : Fin n → ℚ) := by
  simp [lineSum, LinearMap.sum_apply]

theorem lineSum_single (ℓ : P.lines) : P.lineSum (Pi.single ℓ 1) = ℓ := by
  rw [lineSum_apply, Finset.sum_eq_single ℓ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]

theorem lineSum_lineProj (c : P.S → ℚ) : P.lineSum (P.lineProj c) = P.qlin c := by
  rw [lineSum_apply, qlin_apply]
  simp only [lineProj_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hq : P.qvec g = 0
  · rw [hq, smul_zero]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [ite_eq_right, zero_mul, zero_smul]
    rw [lineRep_zero]
    exact fun h => P.ne_zero_of_mem_lines ℓ.2 h.symm
  · rw [Finset.sum_eq_single ⟨_, P.lineRep_mem_lines hq⟩]
    · rw [ite_eq_left rfl, mul_comm, mul_smul, coef_smul]
    · intro ℓ _ hne
      rw [ite_eq_right, zero_mul, zero_smul]
      exact fun h => hne (Subtype.ext h.symm)
    · exact fun h => absurd (Finset.mem_univ _) h

theorem single_mem_range_lineProj (ℓ : P.lines) :
    (fun ℓ' => if ℓ = ℓ' then (1 : ℚ) else 0) ∈ LinearMap.range P.lineProj := by
  obtain ⟨g, hg, hgℓ⟩ := P.mem_lines.mp ℓ.2
  have hc : P.coef g ≠ 0 := by
    intro h; apply hg; rw [← P.coef_smul g, h, zero_smul]
  refine ⟨Pi.single g (P.coef g)⁻¹, ?_⟩
  funext ℓ'
  rw [lineProj_apply, Finset.sum_eq_single g]
  · rw [Pi.single_eq_same]
    by_cases h : ℓ = ℓ'
    · subst h; rw [ite_eq_left hgℓ, ite_eq_left rfl, mul_inv_cancel₀ hc]
    · rw [ite_eq_right, ite_eq_right h, zero_mul]
      exact fun h' => h (Subtype.ext (hgℓ.symm.trans h'))
  · intro h _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
  · exact fun h => absurd (Finset.mem_univ g) h

theorem lineProj_surjective : Function.Surjective P.lineProj := by
  rw [← LinearMap.range_eq_top]
  refine eq_top_iff.mpr fun y _ => ?_
  rw [pi_eq_sum_univ y]
  exact sum_mem fun ℓ _ => smul_mem _ _ (P.single_mem_range_lineProj ℓ)

theorem range_lineSum : LinearMap.range P.lineSum = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨c, rfl⟩ : z ∈ LinearMap.range P.qlin := by rw [P.range_qlin.1]; trivial
  exact ⟨P.lineProj c, P.lineSum_lineProj c⟩

theorem span_lines : span ℚ (P.lines : Set (Fin n → ℚ)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨y, rfl⟩ : z ∈ LinearMap.range P.lineSum := by rw [P.range_lineSum]; trivial
  rw [lineSum_apply]
  exact sum_mem fun ℓ _ => smul_mem _ _ (subset_span ℓ.2)

theorem le_card_lines : n ≤ P.lines.card := by
  have : finrank ℚ (span ℚ (P.lines : Set (Fin n → ℚ))) ≤ P.lines.card :=
    finrank_span_finset_le_card _
  rwa [P.span_lines, finrank_top, Module.finrank_fin_fun] at this

/-! #### The twisted relators -/

/-- The linear map `(c, a) ↦ (P_F c, a + ψ(c))`. -/
noncomputable def twist :
    ((P.S → ℚ) × (LtPair n → ℚ)) →ₗ[ℚ] ((P.lines → ℚ) × (LtPair n → ℚ)) :=
  LinearMap.prod (P.lineProj ∘ₗ LinearMap.fst ℚ _ _)
    (LinearMap.snd ℚ _ _ + P.psi ∘ₗ LinearMap.fst ℚ _ _)

theorem twist_apply (c : P.S → ℚ) (a : LtPair n → ℚ) :
    P.twist (c, a) = (P.lineProj c, a + P.psi c) := rfl

/-- The vectors `y ∈ ℚ^F` supported on `L`. -/
def supported (L : Finset (Fin n → ℚ)) : Submodule ℚ (P.lines → ℚ) :=
  Submodule.pi {ℓ | (ℓ : Fin n → ℚ) ∉ L} fun _ => ⊥

theorem mem_supported {L : Finset (Fin n → ℚ)} {y : P.lines → ℚ} :
    y ∈ P.supported L ↔ ∀ ℓ : P.lines, (ℓ : Fin n → ℚ) ∉ L → y ℓ = 0 := by
  simp [supported, Submodule.mem_pi]

theorem supported_mono {L L' : Finset (Fin n → ℚ)} (h : L ⊆ L') :
    P.supported L ≤ P.supported L' := fun _ hy =>
  P.mem_supported.mpr fun ℓ hℓ => P.mem_supported.mp hy ℓ fun h' => hℓ (h h')

/-- The space `(ker M̄ ∩ ℚ^L) × Λ²(span L)` that contains the twisted relators on `L`. -/
noncomputable def box (L : Finset (Fin n → ℚ)) :
    Submodule ℚ ((P.lines → ℚ) × (LtPair n → ℚ)) :=
  (LinearMap.ker P.lineSum ⊓ P.supported L).prod (altSpan (span ℚ (L : Set (Fin n → ℚ))))

theorem box_mono {L L' : Finset (Fin n → ℚ)} (h : L ⊆ L') : P.box L ≤ P.box L' :=
  Submodule.prod_mono (inf_le_inf_left _ (P.supported_mono h))
    (altSpan_mono (span_mono (Finset.coe_subset.mpr h)))

theorem finrank_box_le (L : Finset (Fin n → ℚ)) :
    finrank ℚ (P.box L) ≤ finrank ℚ (LinearMap.ker P.lineSum ⊓ P.supported L : Submodule ℚ _) +
      (finrank ℚ (span ℚ (L : Set (Fin n → ℚ)))).choose 2 := by
  rw [box, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  exact Nat.add_le_add_left (finrank_altSpan_le _) _

theorem finrank_supported_le (L : Finset (Fin n → ℚ)) : finrank ℚ (P.supported L) ≤ L.card := by
  classical
  let T := Finset.univ.filter fun ℓ : P.lines => (ℓ : Fin n → ℚ) ∈ L
  let u : P.lines → P.lines → ℚ := fun ℓ ℓ' => if ℓ = ℓ' then 1 else 0
  have hle : P.supported L ≤ span ℚ ((T.image u : Finset _) : Set (P.lines → ℚ)) := by
    intro y hy
    rw [pi_eq_sum_univ y]
    refine sum_mem fun ℓ _ => ?_
    by_cases hℓ : (ℓ : Fin n → ℚ) ∈ L
    · exact smul_mem _ _ (subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩))))
    · rw [P.mem_supported.mp hy ℓ hℓ, zero_smul]; exact zero_mem _
  have hT : T.card ≤ L.card :=
    Finset.card_le_card_of_injOn Subtype.val (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
      (fun _ _ _ _ h => Subtype.ext h)
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_finset_le_card _).trans (Finset.card_image_le.trans hT))

/-- `dim (ker M̄ ∩ ℚ^L) + dim span L ≤ |L|` for `L ⊆ F`. -/
theorem finrank_ker_inf_add_le {L : Finset (Fin n → ℚ)} (hL : L ⊆ P.lines) :
    finrank ℚ (LinearMap.ker P.lineSum ⊓ P.supported L : Submodule ℚ _) +
      finrank ℚ (span ℚ (L : Set (Fin n → ℚ))) ≤ L.card := by
  have hrn := LinearMap.rank_map_add_rank_inf_ker P.lineSum (P.supported L)
  rw [← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank] at hrn
  have hrn' : finrank ℚ (map P.lineSum (P.supported L)) +
      finrank ℚ (P.supported L ⊓ LinearMap.ker P.lineSum : Submodule ℚ _) =
      finrank ℚ (P.supported L) := by exact_mod_cast hrn
  have h1 : span ℚ (L : Set (Fin n → ℚ)) ≤ map P.lineSum (P.supported L) := by
    rw [span_le]
    intro x hx
    refine ⟨Pi.single ⟨x, hL hx⟩ 1, P.mem_supported.mpr fun ℓ hℓ => ?_, P.lineSum_single _⟩
    rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hℓ hx
  have h2 := Submodule.finrank_mono h1
  have h3 := P.finrank_supported_le L
  rw [inf_comm]
  omega

theorem card_le_finrank_of_le_one {L : Finset (Fin n → ℚ)} (hL : L ⊆ P.lines)
    (h : finrank ℚ (span ℚ (L : Set (Fin n → ℚ))) ≤ 1) :
    L.card ≤ finrank ℚ (span ℚ (L : Set (Fin n → ℚ))) := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  have h1 : L = {u} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun v hv => ?_⟩
    obtain ⟨c, hc⟩ := exists_smul_of_finrank_le_one h (subset_span hv) (subset_span hu)
      (P.ne_zero_of_mem_lines (hL hu))
    exact P.eq_of_mem_lines (hL hv) (hL hu) c hc
  rw [h1, Finset.coe_singleton, finrank_span_singleton (P.ne_zero_of_mem_lines (hL hu)),
    Finset.card_singleton]

/-! #### The twisted image of a relator -/

/-- The set `{ℓ_g : g ∈ supp r}` of representatives of the lines of a relator. -/
noncomputable def edge (r : Word3 P.S) : Finset (Fin n → ℚ) :=
  r.supp.image fun g => lineRep (P.qvec g)

theorem span_edge (r : Word3 P.S) :
    span ℚ (P.edge r : Set (Fin n → ℚ)) = P.planeOf r := by
  apply le_antisymm
  · rw [span_le]
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (span_singleton_le_iff_mem _ (P.planeOf r)).mpr
      (subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hg))) (lineRep_mem _)
  · rw [planeOf, span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact (span_singleton_le_iff_mem _ _).mpr
      (subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))) (mem_span_lineRep _)

theorem twist_relVec (x : FreeGroup P.S) :
    P.twist (relVec P.rels P.φ₀ x) = (P.lineProj (Multiplicative.toAdd (abVec x)),
      (heisLift P.rels P.φ₀ x).a + P.psi (Multiplicative.toAdd (abVec x))) := rfl

/-- The twisted image of a relator `r` lies in `box (edge r)`. -/
theorem twist_relVec_mem {r : Word3 P.S} (hr : r ∈ P.R) :
    P.twist (relVec P.rels P.φ₀ r.toFreeGroup) ∈ P.box (P.edge r) := by
  have hr0 := P.presVec_rel hr
  obtain ⟨w, hw, hrw⟩ := exists_isNormal_isConj r
  obtain ⟨c, hc⟩ := isConj_iff.mp hrw
  have hrel : relVec P.rels P.φ₀ w.toFreeGroup = relVec P.rels P.φ₀ r.toFreeGroup := by
    rw [← hc, relVec_conj _ _ c hr0]
  have hw0 : presVec P.rels P.φ₀ w.toFreeGroup = 0 := by
    rw [← hc, presVec_mul, presVec_mul, presVec_inv, hr0]; abel
  have hcl : w.toFreeGroup ∈ Subgroup.closure (FreeGroup.of '' {g | P.qvec g ∈ P.planeOf r}) := by
    refine sylProd_mem_closure fun p hp => ?_
    have : p.1 ∈ r.supp := by
      rw [← gens_eq_supp_of_isConj hw hrw]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
    exact show P.qvec p.1 ∈ P.planeOf r from
      subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr this))
  have hcen := (P.central_mem (P.planeOf r) hcl).2
  have hq0 : quad (0 : Fin n → ℚ) = 0 := by funext p; simp [quad, heisCocycle]
  rw [hw0, hq0, sub_zero] at hcen
  have e1 : (heisLift P.rels P.φ₀ w.toFreeGroup).a = (heisLift P.rels P.φ₀ r.toFreeGroup).a :=
    congrArg Prod.snd hrel
  have e2 : Multiplicative.toAdd (abVec w.toFreeGroup) =
      Multiplicative.toAdd (abVec r.toFreeGroup) := congrArg Prod.fst hrel
  rw [e1, e2] at hcen
  rw [twist_relVec]
  refine Submodule.mem_prod.mpr ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, lineSum_lineProj, qlin_abVec, hr0]
  · refine P.mem_supported.mpr fun ℓ hℓ => ?_
    show P.lineProj _ ℓ = 0
    rw [lineProj_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    by_cases hg : g ∈ r.supp
    · rw [ite_eq_right, zero_mul]
      intro h
      exact hℓ (h ▸ Finset.mem_image_of_mem _ hg)
    · rw [toAdd_abVec_toFreeGroup, expSum_eq_zero_of_notMem_supp hg, Int.cast_zero, mul_zero]
  · rw [span_edge]; exact hcen

/-- A relator with `dim U_r ≤ 1` has twisted image `0`. -/
theorem twist_relVec_eq_zero {r : Word3 P.S} (hr : r ∈ P.R)
    (h1 : finrank ℚ (P.planeOf r) ≤ 1) : P.twist (relVec P.rels P.φ₀ r.toFreeGroup) = 0 := by
  classical
  obtain ⟨hk, ha⟩ := Submodule.mem_prod.mp (P.twist_relVec_mem hr)
  obtain ⟨hk, hs⟩ := Submodule.mem_inf.mp hk
  let L := (P.edge r).filter (· ∈ P.lines)
  have hL : L ⊆ P.lines := fun x hx => (Finset.mem_filter.mp hx).2
  have hspan : finrank ℚ (span ℚ (L : Set (Fin n → ℚ))) ≤ 1 :=
    (Submodule.finrank_mono (span_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).trans
      (by rw [span_edge]; exact h1)
  have hb := P.finrank_ker_inf_add_le hL
  have hc := P.card_le_finrank_of_le_one hL hspan
  have h0 : finrank ℚ (LinearMap.ker P.lineSum ⊓ P.supported L : Submodule ℚ _) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h0
  have hy : (P.twist (relVec P.rels P.φ₀ r.toFreeGroup)).1 ∈
      (LinearMap.ker P.lineSum ⊓ P.supported L : Submodule ℚ _) := by
    refine Submodule.mem_inf.mpr ⟨hk, P.mem_supported.mpr fun ℓ hℓ => ?_⟩
    exact P.mem_supported.mp hs ℓ fun h => hℓ (Finset.mem_filter.mpr ⟨h, ℓ.2⟩)
  rw [h0, Submodule.mem_bot] at hy
  have hA : altSpan (span ℚ (P.edge r : Set (Fin n → ℚ))) = ⊥ := by
    rw [← Submodule.finrank_eq_zero, span_edge]
    have := finrank_altSpan_le (P.planeOf r)
    rw [Nat.choose_eq_zero_of_lt (by omega : finrank ℚ (P.planeOf r) < 2)] at this
    omega
  rw [hA, Submodule.mem_bot] at ha
  exact Prod.ext hy ha

/-- A relator with `dim U_r = 2` gives an edge of the hypergraph on `F`. -/
theorem edge_spec {r : Word3 P.S} (hr : r ∈ P.R) (h2 : finrank ℚ (P.planeOf r) = 2) :
    P.edge r ⊆ P.lines ∧ (P.edge r).card = 3 ∧
      finrank ℚ (span ℚ (P.edge r : Set (Fin n → ℚ))) = 2 := by
  have h3 := P.card_supp_eq_three hr h2
  have hne : ∀ g ∈ r.supp, P.qvec g ≠ 0 := by
    intro g hg
    obtain ⟨h, hh, hhg⟩ := Finset.exists_mem_ne (by omega : 1 < r.supp.card) g
    exact ne_zero_of_finrank_pair (P.finrank_pair_of_mem hr h2 hg hh (Ne.symm hhg))
  refine ⟨fun x hx => ?_, ?_, by rw [span_edge, h2]⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    exact P.lineRep_mem_lines (hne g hg)
  · rw [edge, Finset.card_image_of_injOn, h3]
    intro g hg h hh hgh
    by_contra hne'
    exact lineRep_ne_of_finrank_pair (P.finrank_pair_of_mem hr h2 hg hh hne') hgh

end ThreePres

/-! ### Theorems 3.20, 3.21 and 1.1(b) -/

theorem card_filter_coe {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : s => p i).card = (s.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ s))]
  congr 1
  ext x
  simp [and_comm]

namespace ThreePres

variable {n : ℕ} (P : ThreePres (Multiplicative (Fin n → ℤ)))

/-- The dimension count behind Theorem 3.20: for every `λ > 0` there is `d ≤ 13|F| / λ` with
`C(n, 2) ≤ C(d, 2) + λ|F|`, where `F` is the set of lines `ℚ·φ(g)`. -/
theorem exists_choose_two_le {lam : ℝ} (hlam : 0 < lam) :
    ∃ d : ℕ, (d : ℝ) ≤ 13 * P.lines.card / lam ∧
      (n.choose 2 : ℝ) ≤ (d.choose 2 : ℝ) + lam * P.lines.card := by
  classical
  obtain ⟨-, hker⟩ := P.range_qlin
  let sF : Finset ((P.lines → ℚ) × (LtPair n → ℚ)) :=
    P.R.image fun r => P.twist (relVec P.rels P.φ₀ r.toFreeGroup)
  let V := span ℚ (sF : Set ((P.lines → ℚ) × (LtPair n → ℚ)))
  -- `ker M̄ × ℚ^{C(n, 2)} ⊆ V`
  have hkerV : (LinearMap.ker P.lineSum).prod ⊤ ≤ V := by
    rintro ⟨y, a⟩ hya
    have hy : P.lineSum y = 0 := (Submodule.mem_prod.mp hya).1
    obtain ⟨c, rfl⟩ := P.lineProj_surjective y
    have hc : c ∈ LinearMap.ker P.qlin := by
      rw [LinearMap.mem_ker, ← lineSum_lineProj]; exact hy
    have hmem : (c, a - P.psi c) ∈ relSpan P.rels P.φ₀ :=
      hker (Submodule.mem_prod.mpr ⟨hc, trivial⟩)
    have hle : relSpan P.rels P.φ₀ ≤ V.comap P.twist := by
      rw [relSpan, span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
    have := hle hmem
    rwa [Submodule.mem_comap, twist_apply, sub_add_cancel] at this
  have hdimV : P.lines.card + n.choose 2 ≤ finrank ℚ V + n := by
    have h1 := Submodule.finrank_mono hkerV
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top,
      Module.finrank_fintype_fun_eq_card, card_ltPair] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker P.lineSum
    rw [P.range_lineSum, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at h2
    omega
  -- a basis of `V` consisting of twisted relators
  obtain ⟨b, hbs, hbspan, hbli⟩ :=
    exists_linearIndependent ℚ (sF : Set ((P.lines → ℚ) × (LtPair n → ℚ)))
  have hbfin : b.Finite := sF.finite_toSet.subset hbs
  let bF := hbfin.toFinset
  have hbF : (bF : Set ((P.lines → ℚ) × (LtPair n → ℚ))) = b := hbfin.coe_toFinset
  have hli : LinearIndepOn ℚ id (bF : Set ((P.lines → ℚ) × (LtPair n → ℚ))) := by
    rw [hbF]; exact hbli
  have hcardb : bF.card = finrank ℚ V := by
    rw [← finrank_span_finset_eq_card hli, hbF, hbspan]
  have hex : ∀ x ∈ bF, ∃ r, r ∈ P.R ∧ P.twist (relVec P.rels P.φ₀ r.toFreeGroup) = x := by
    intro x hx
    have : x ∈ (sF : Set ((P.lines → ℚ) × (LtPair n → ℚ))) := hbs (by rw [← hbF]; exact hx)
    exact Finset.mem_image.mp this
  have : Nonempty (Word3 P.S) := ⟨⟨[], by simp⟩⟩
  choose! rOf hrR hrx using hex
  have h2 : ∀ x ∈ bF, finrank ℚ (P.planeOf (rOf x)) = 2 := by
    intro x hx
    have := P.finrank_planeOf_le (hrR x hx)
    by_contra h
    refine hli.ne_zero (Finset.mem_coe.mpr hx) ?_
    rw [id, ← hrx x hx]
    exact P.twist_relVec_eq_zero (hrR x hx) (by omega)
  -- the edges inside `L` give independent vectors of `box L`
  have hcount : ∀ L : Finset (Fin n → ℚ),
      (Finset.univ.filter fun x : bF => P.edge (rOf x) ⊆ L).card ≤ finrank ℚ (P.box L) := by
    intro L
    rw [card_filter_coe bF (fun x => P.edge (rOf x) ⊆ L)]
    have hli' : LinearIndepOn ℚ id
        ((bF.filter fun x => P.edge (rOf x) ⊆ L : Finset _) :
          Set ((P.lines → ℚ) × (LtPair n → ℚ))) :=
      hli.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [← finrank_span_finset_eq_card hli']
    refine Submodule.finrank_mono (span_le.mpr fun x hx => ?_)
    obtain ⟨hxb, hxL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    rw [← hrx x hxb]
    exact P.box_mono hxL (P.twist_relVec_mem (hrR x hxb))
  have hH : IsPlanarHypergraph ℚ P.lines fun x : bF => P.edge (rOf x) :=
    { ne_zero := fun u hu => P.ne_zero_of_mem_lines hu
      not_collinear := fun u hu v hv huv c h => huv (P.eq_of_mem_lines hu hv c h)
      subset := fun x => (P.edge_spec (hrR x x.2) (h2 x x.2)).1
      card_eq := fun x => (P.edge_spec (hrR x x.2) (h2 x x.2)).2.1
      finrank_eq := fun x => (P.edge_spec (hrR x x.2) (h2 x x.2)).2.2
      sparse := fun L hL hL2 => by
        have h1 := hcount L
        have h3 := P.finrank_box_le L
        have h4 := P.finrank_ker_inf_add_le hL
        rw [hL2, Nat.choose_self] at h3
        rw [hL2] at h4
        omega }
  obtain ⟨F', hF'F, hmiss, hdim⟩ := theorem_3_19_le hH hlam
  refine ⟨finrank ℚ (span ℚ (F' : Set (Fin n → ℚ))), hdim, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset bF))
    (fun x => P.edge (rOf x) ⊆ F')
  rw [Finset.card_univ, Fintype.card_coe] at hsplit
  have hin := hcount F'
  have hbox := P.finrank_box_le F'
  have hkF := P.finrank_ker_inf_add_le hF'F
  -- `n ≤ dim span F' + |F \ F'|`
  have hspan : n ≤ finrank ℚ (span ℚ (F' : Set (Fin n → ℚ))) + (P.lines \ F').card := by
    have hle : (⊤ : Submodule ℚ (Fin n → ℚ)) ≤ span ℚ (F' : Set (Fin n → ℚ)) ⊔
        span ℚ ((P.lines \ F' : Finset (Fin n → ℚ)) : Set (Fin n → ℚ)) := by
      rw [← span_union, ← P.span_lines]
      refine span_mono fun x hx => ?_
      by_cases h : x ∈ F'
      · exact Or.inl h
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hx, h⟩))
    have h1 := Submodule.finrank_mono hle
    rw [finrank_top, Module.finrank_fin_fun] at h1
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (span ℚ (F' : Set (Fin n → ℚ)))
      (span ℚ ((P.lines \ F' : Finset (Fin n → ℚ)) : Set (Fin n → ℚ)))
    have h3 : finrank ℚ (span ℚ ((P.lines \ F' : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))) ≤
        (P.lines \ F').card := finrank_span_finset_le_card _
    omega
  have hsd := Finset.card_sdiff_add_card_eq_card hF'F
  have hnat : n.choose 2 ≤ (finrank ℚ (span ℚ (F' : Set (Fin n → ℚ)))).choose 2 +
      (Finset.univ.filter fun x : bF => ¬ P.edge (rOf x) ⊆ F').card := by
    omega
  calc (n.choose 2 : ℝ) ≤ ((finrank ℚ (span ℚ (F' : Set (Fin n → ℚ)))).choose 2 : ℝ) +
        ((Finset.univ.filter fun x : bF => ¬ P.edge (rOf x) ⊆ F').card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ _ := by linarith [hmiss]

/-- **Theorem 3.20 of arXiv:2109.11952**, with the constant `26`: a 3-presentation
`⟨S | R⟩ ≅ ℤⁿ` has `n (C(n, 2) − C(⌊n/2⌋, 2)) ≤ 26 |S|²`; hence `|S| = Ω(n^{3/2})`. -/
theorem theorem_3_20 :
    (n : ℝ) * ((n.choose 2 : ℝ) - ((n / 2).choose 2 : ℝ)) ≤ 26 * (Fintype.card P.S : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul]; positivity
  have hF : 0 < P.lines.card := hn.trans_le P.le_card_lines
  have hf : (0 : ℝ) < P.lines.card := by exact_mod_cast hF
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨d, hd, hcount⟩ := P.exists_choose_two_le (lam := 26 * P.lines.card / n) (by positivity)
  have he : 13 * (P.lines.card : ℝ) / (26 * P.lines.card / n) = n / 2 := by
    field_simp; ring
  rw [he] at hd
  have hdn : d ≤ n / 2 := by
    have : ((d * 2 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    have : d * 2 ≤ n := by exact_mod_cast this
    omega
  have hch : (d.choose 2 : ℝ) ≤ ((n / 2).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 hdn
  have hk : (P.lines.card : ℝ) ≤ Fintype.card P.S := by exact_mod_cast P.card_lines_le
  calc (n : ℝ) * ((n.choose 2 : ℝ) - ((n / 2).choose 2 : ℝ)) ≤
        (n : ℝ) * (26 * P.lines.card / n * P.lines.card) :=
        mul_le_mul_of_nonneg_left (by linarith) hnR.le
    _ = 26 * (P.lines.card : ℝ) ^ 2 := by field_simp
    _ ≤ 26 * (Fintype.card P.S : ℝ) ^ 2 := by gcongr

/-- Theorem 3.20 as an inequality of natural numbers: `3n³ ≤ 208 |S|² + 4n²`. -/
theorem theorem_3_20' : 3 * n ^ 3 ≤ 208 * Fintype.card P.S ^ 2 + 4 * n ^ 2 := by
  have h := P.theorem_3_20
  rw [Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ] at h
  have hm : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
  have hm0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h4 : (n : ℝ) * (4 * ((n / 2 : ℕ) : ℝ) ^ 2) ≤ n * n ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hn0
  have : (3 * n ^ 3 : ℝ) ≤ 208 * (Fintype.card P.S : ℝ) ^ 2 + 4 * n ^ 2 := by
    nlinarith [mul_nonneg hn0 hm0]
  exact_mod_cast this

end ThreePres

open AbstractSimplicialComplex in
/-- **Theorem 3.21 of arXiv:2109.11952.** A simplicial complex on `k` vertices with `π₁ ≅ ℤⁿ` has
`3n³ ≤ 52 k⁴ + 4n²`; hence `k = Ω(n^{3/4})`. -/
theorem theorem_3_21 {V : Type} [Fintype V] (X : AbstractSimplicialComplex V) (v₀ : V) {n : ℕ}
    (e : FundamentalGroup (Realization X) (vertex X v₀) ≃* Multiplicative (Fin n → ℤ)) :
    3 * n ^ 3 ≤ 52 * Fintype.card V ^ 4 + 4 * n ^ 2 := by
  obtain ⟨P, hS, -⟩ := lemma_3_3 X v₀ e
  have h := P.theorem_3_20'
  have h2 : 2 * (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := by
    rw [Nat.choose_two_right, mul_comm]
    exact (Nat.div_mul_le_self _ 2).trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h3 : Fintype.card P.S ^ 2 ≤ (Fintype.card V).choose 2 ^ 2 := Nat.pow_le_pow_left hS 2
  have h4 : (2 * (Fintype.card V).choose 2) ^ 2 ≤ (Fintype.card V ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h2 2
  nlinarith

open AbstractSimplicialComplex in
/-- **Theorem 1.1(b) of arXiv:2109.11952.** A simplicial complex on `k` vertices with
`π₁ ≅ ℤⁿ` has `n³ ≤ 26 k⁴`, so `k = Ω(n^{3/4})`. -/
theorem theorem_1_1_b {V : Type} [Fintype V] (X : AbstractSimplicialComplex V) (v₀ : V) {n : ℕ}
    (e : FundamentalGroup (Realization X) (vertex X v₀) ≃* Multiplicative (Fin n → ℤ)) :
    n ^ 3 ≤ 26 * Fintype.card V ^ 4 := by
  have h := theorem_3_21 X v₀ e
  have hp := (proposition_3_5 X v₀ e).2
  have hk : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hk4 : 1 ≤ Fintype.card V ^ 4 := Nat.one_le_pow _ _ hk
  have hk34 : Fintype.card V ^ 3 ≤ Fintype.card V ^ 4 := Nat.pow_le_pow_right hk (by norm_num)
  by_cases hn : 4 ≤ n
  · have : 4 * n ^ 2 ≤ n ^ 3 :=
      calc 4 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
        _ = n ^ 3 := by ring
    linarith
  · interval_cases n <;> norm_num at hp ⊢ <;> omega

end FreeAbelianPi1
