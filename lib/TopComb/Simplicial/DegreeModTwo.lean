module

public import TopComb.Simplicial.HemisphereTriangulation
public import Mathlib.Combinatorics.Colex
public import TopComb.Simplicial.CSTriangulation

/-!
# The mod-2 degree of simplicial maps between triangulated spheres

Proposition 2.4.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003; corrected
2nd printing 2008), and its proof, Tucker's proof as presented by Lefschetz. Let `T` be a
triangulation of `Bⁿ` respecting the hemispheres (`TopComb.HemisphereTriangulation`), `K` its part
triangulating `Sⁿ⁻¹`, `L` an antipodally symmetric triangulation of `Sⁿ⁻¹`
(`TopComb.SphereTriangulation`) and `f` a simplicial map of `K` into `L`. For an
`(n - 1)`-simplex `τ` of `L`, `preimageCount T.toBallTriangulation f τ` is the number of
`(n - 1)`-simplices `σ` of `K` with `f(σ) = τ`.

* `DegreeModTwo.even_or_odd` (i): either every `(n - 1)`-simplex of `L` has an even number of
  preimages, or every one has an odd number;
* `DegreeModTwo.even_of_extends` (ii): if `f` extends to a simplicial map of `T` into `L`, every
  `(n - 1)`-simplex of `L` has an even number of preimages;
* `DegreeModTwo.odd_of_antipodal` (iii): if `f` is antipodal, every one has an odd number.

The chains are the set-indexed chains of `TopComb.SetChain` with coefficients `ℤ/2` on linear
orders of the (finite) vertex sets, chosen in the proofs; `f#` is `TopComb.SetChain.pushTwo f`.
The topological inputs are `TopComb.SphereCycles.eq_zero_or_eq_topChain` (the only top cycles of
a triangulated sphere) and `TopComb.BallCycles.bd_faceChain_ball` (the boundary of a triangulated
ball), applied to `T`, to its hemispheres and to `L`.
-/

@[expose] public section

noncomputable section

open Finset Function AbstractSimplicialComplex Metric TopComb.Examples TopComb.SetChain
  TopComb.SphereCycles TopComb.Hemi

namespace TopComb

open Classical in
/-- A finite triangulation of the unit sphere `Sⁿ⁻¹ ⊆ ℝⁿ` that is antipodally symmetric: an
abstract simplicial complex `K` with a homeomorphism `h` of its realization with `Sⁿ⁻¹` and a
vertex map `ν`, simplicial on `K`, realizing the antipodal map `x ↦ -x`. This is
`TopComb.CSTriangulation (n - 1)` (`toCSTriangulation`, `ofCSTriangulation`), indexed like
`TopComb.BallTriangulation n` by the ambient dimension, so that `n = 0` (`S⁻¹ = ∅`) is allowed. -/
structure SphereTriangulation (n : ℕ) (W : Type*) where
  /-- The abstract simplicial complex. -/
  K : AbstractSimplicialComplex W
  /-- The homeomorphism of the realization with the sphere. -/
  h : K.Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  /-- The antipodal vertex map. -/
  ν : W → W
  map_faces : ∀ σ ∈ K, σ.image ν ∈ K
  /-- `ν`, extended linearly, realizes `x ↦ -x`. -/
  equivariant : ∀ p q : K.Realization, q.1 = Finsupp.mapDomain ν p.1 → h q = -h p

/-- The number of `(n - 1)`-simplices `σ` of the boundary of `T` with `f(σ) = τ`. -/
def preimageCount {n : ℕ} {V W : Type*} [DecidableEq W] (T : BallTriangulation n V) (f : V → W)
    (τ : Finset W) : ℕ :=
  {σ : Finset V | σ ∈ T.boundary ∧ #σ = n ∧ σ.image f = τ}.ncard

namespace DegreeModTwo

/-! ### Chains over `ℤ/2` -/

section Chains

variable {W : Type*} [LinearOrder W]

omit [LinearOrder W] in
theorem add_self_chain (x : Finset W →₀ ZMod 2) : x + x = 0 := by
  ext s
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  generalize x s = a
  revert a
  decide

theorem pushTwo_id (c : Finset W →₀ ZMod 2) : pushTwo id c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single s a =>
    rw [pushTwo_single, pushFace_of_injOn (Set.injOn_id _), Finset.image_id, Finsupp.smul_single,
      smul_eq_mul, mul_one]

variable {ν : W → W} (hν : ∀ w, ν (ν w) = w)

include hν in
theorem image_image_nu (s : Finset W) : (s.image ν).image ν = s := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := s)]
  exact Finset.image_congr fun v _ => hν v

include hν in
/-- For an involution, `ν#c` at `t` is `c` at `ν(t)`. -/
theorem pushTwo_apply_inv (c : Finset W →₀ ZMod 2) (t : Finset W) :
    pushTwo ν c t = c (t.image ν) := by
  have hinj : Injective ν := fun a b h => by rw [← hν a, ← hν b, h]
  rw [pushTwo_apply]
  by_cases ht : c (t.image ν) = 0
  · rw [ht]
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [Finset.mem_filter] at hs
    rw [← image_image_nu hν s, hs.2.1]
    exact ht
  · rw [Finset.sum_eq_single_of_mem (t.image ν)]
    · simp only [Finset.mem_filter, Finsupp.mem_support_iff]
      refine ⟨ht, image_image_nu hν t, ?_⟩
      rw [Finset.card_image_of_injective _ hinj]
    · intro s hs hne
      simp only [Finset.mem_filter] at hs
      exact absurd (by rw [← hs.2.1, image_image_nu hν s]) hne

include hν in
theorem pushTwo_pushTwo (c : Finset W →₀ ZMod 2) : pushTwo ν (pushTwo ν c) = c := by
  rw [pushTwo_comp, show ν ∘ ν = id from funext hν, pushTwo_id]

include hν in
/-- A `ν`-symmetric chain without `ν`-invariant faces is `E + ν#E`. -/
theorem exists_split {D : Finset W →₀ ZMod 2} (hD : pushTwo ν D = D)
    (hfix : ∀ s, D s ≠ 0 → s.image ν ≠ s) :
    ∃ E : Finset W →₀ ZMod 2, D = E + pushTwo ν E ∧ ∀ s, E s ≠ 0 → D s ≠ 0 := by
  classical
  refine ⟨D.filter fun s => toColex s < toColex (s.image ν), ?_, fun s hs => ?_⟩
  · ext t
    rw [Finsupp.add_apply, pushTwo_apply_inv hν, Finsupp.filter_apply, Finsupp.filter_apply,
      image_image_nu hν]
    have hDt : D (t.image ν) = D t := by rw [← pushTwo_apply_inv hν, hD]
    rw [hDt]
    by_cases h0 : D t = 0
    · simp [h0]
    · have hne : toColex t ≠ toColex (t.image ν) := fun h =>
        hfix t h0 (toColex_inj.1 h).symm
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h, not_lt.2 h.le]
      · simp [h, not_lt.2 h.le]
  · rw [Finsupp.filter_apply] at hs
    split_ifs at hs
    · exact hs
    · exact absurd rfl hs

include hν in
/-- The count `ε(c) = ∑_{w < ν w} c({w})`: `ε(c + ν#c)` is the augmentation of `c`. -/
theorem eps_add_pushTwo [Fintype W] (hfixv : ∀ w, ν w ≠ w) (c : Finset W →₀ ZMod 2) :
    ∑ w ∈ univ.filter (fun w => w < ν w), (c + pushTwo ν c) {w} = bd (ZMod 2) c ∅ := by
  rw [BallCycles.bd_apply_zmodTwo]
  simp only [Finset.notMem_empty, ↓reduceIte, insert_empty_eq, Finsupp.add_apply,
    Finset.sum_add_distrib, pushTwo_apply_inv hν, Finset.image_singleton]
  have hre : ∑ w ∈ univ.filter (fun w => w < ν w), c {ν w} =
      ∑ w ∈ univ.filter (fun w => ¬ w < ν w), c {w} := by
    refine Finset.sum_nbij' ν ν (fun w hw => ?_) (fun w hw => ?_) (fun w _ => hν w)
      (fun w _ => hν w) (fun w _ => rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [hν]
      exact not_lt.2 hw.le
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases lt_or_eq_of_le (not_lt.1 hw) with h | h
      · rwa [hν]
      · exact absurd h (hfixv w)
  rw [hre, Finset.sum_filter_add_sum_filter_not]

end Chains

/-! ### The induction of part (iii) -/

section Induction

variable {W : Type*} [LinearOrder W] [Fintype W] {ν : W → W} (hν : ∀ w, ν (ν w) = w)
  (hfixv : ∀ w, ν w ≠ w) {S : Set (Finset W)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
  (hfix : ∀ s ∈ S, s.Nonempty → s.image ν ≠ s)

include hν hfixv hS hfix in
/-- **The chain argument of Proposition 2.4.1(iii).** Chains `C⁺ₖ`, `C⁻ₖ = ν#C⁺ₖ` (`k < n`) with
`∂C⁺ₖ₊₁ = C⁺ₖ + C⁻ₖ` cannot have `C⁺ₙ₋₁ + C⁻ₙ₋₁ = 0` when `C⁺₀` is a single vertex: going down,
`C⁺ₖ + C⁻ₖ` is the boundary of a `ν`-symmetric chain, and for `k = 0` this contradicts the count
`ε(c) = ∑_{w < ν w} c({w})`, which is `1` on `{a} + {ν a}` and `0` on boundaries of symmetric
chains. -/
theorem false_of_chains {n : ℕ} (hn : 0 < n) (Cp Cm : ℕ → Finset W →₀ ZMod 2)
    (hsupp : ∀ k < n, supp (ZMod 2) S (k + 1) (Cp k))
    (h1 : ∀ j, j + 1 < n → bd (ZMod 2) (Cp (j + 1)) = Cp j + Cm j)
    (h2 : ∀ k < n, pushTwo ν (Cp k) = Cm k)
    (h3 : Cp (n - 1) + Cm (n - 1) = 0) (a : W) (h4 : Cp 0 = Finsupp.single {a} 1) : False := by
  have hfixD : ∀ (j : ℕ) (D : Finset W →₀ ZMod 2), supp (ZMod 2) S (j + 1) D →
      ∀ s, D s ≠ 0 → s.image ν ≠ s := fun j D hD s hs => by
    obtain ⟨hsS, hsc⟩ := (supp_iff _).1 hD s hs
    exact hfix s hsS (Finset.card_pos.1 (by omega))
  have claim : ∀ i, i ≤ n - 1 → ∃ D, pushTwo ν D = D ∧ supp (ZMod 2) S (n - 1 - i + 2) D ∧
      Cp (n - 1 - i) + Cm (n - 1 - i) = bd (ZMod 2) D := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨0, by simp, Submodule.zero_mem _, by rw [map_zero, Nat.sub_zero, h3]⟩
    | succ i ih =>
      intro hi
      obtain ⟨D, hD, hDs, hDb⟩ := ih (by omega)
      have hk1 : n - 1 - i = n - 1 - (i + 1) + 1 := by omega
      rw [hk1] at hDs hDb
      obtain ⟨E, hDE, hEs⟩ := exists_split hν hD (hfixD _ D hDs)
      have hEsupp : supp (ZMod 2) S (n - 1 - (i + 1) + 1 + 2) E := by
        rw [supp_iff] at hDs ⊢
        exact fun s hs => hDs s (hEs s hs)
      refine ⟨Cp (n - 1 - (i + 1) + 1) + bd (ZMod 2) E, ?_, ?_, ?_⟩
      · have hsum : bd (ZMod 2) E + bd (ZMod 2) (pushTwo ν E) =
            Cp (n - 1 - (i + 1) + 1) + Cm (n - 1 - (i + 1) + 1) := by
          rw [← map_add, ← hDE, hDb]
        have e1 : bd (ZMod 2) (pushTwo ν E) =
            Cp (n - 1 - (i + 1) + 1) + Cm (n - 1 - (i + 1) + 1) + bd (ZMod 2) E := by
          rw [← hsum, add_comm (bd (ZMod 2) E), add_assoc, add_self_chain, add_zero]
        rw [map_add, h2 _ (by omega), ← bd_pushTwo, e1]
        rw [show Cm (n - 1 - (i + 1) + 1) + (Cp (n - 1 - (i + 1) + 1) + Cm (n - 1 - (i + 1) + 1) +
            bd (ZMod 2) E) = Cp (n - 1 - (i + 1) + 1) + bd (ZMod 2) E +
            (Cm (n - 1 - (i + 1) + 1) + Cm (n - 1 - (i + 1) + 1)) by abel, add_self_chain,
          add_zero]
      · exact Submodule.add_mem _ (hsupp _ (by omega)) (supp_bd (ZMod 2) hS hEsupp)
      · rw [map_add, bd_bd, add_zero, h1 _ (by omega)]
  obtain ⟨D, hD, hDs, hDb⟩ := claim (n - 1) le_rfl
  rw [Nat.sub_self] at hDs hDb
  obtain ⟨E, hDE, -⟩ := exists_split hν hD (hfixD _ D hDs)
  have e1 := eps_add_pushTwo hν hfixv (Cp 0)
  have e2 := eps_add_pushTwo hν hfixv (bd (ZMod 2) E)
  rw [h2 0 hn, hDb, hDE, map_add, bd_pushTwo, e2, bd_bd, h4, bd_single_one,
    bdFace_zmodTwo] at e1
  simp at e1

end Induction

/-! ### The antipodal map of `L` -/

end DegreeModTwo

namespace SphereTriangulation

variable {n : ℕ} {W : Type*} (L : SphereTriangulation n W)

theorem eq_zero_of_eq_neg {x : EuclideanSpace ℝ (Fin n)} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem h_vertex_nu (w : W) : L.h (vertex L.K (L.ν w)) = -L.h (vertex L.K w) :=
  L.equivariant _ _ (by rw [vertex_val, vertex_val, Finsupp.mapDomain_single])

theorem nu_nu (w : W) : L.ν (L.ν w) = w := by
  have h := L.h_vertex_nu (L.ν w)
  rw [L.h_vertex_nu w, neg_neg] at h
  exact vertex_injective L.K (L.h.injective h)

theorem nu_ne (w : W) : L.ν w ≠ w := fun hw => by
  have h := L.h_vertex_nu w
  rw [hw] at h
  have h0 : (L.h (vertex L.K w) : EuclideanSpace ℝ (Fin n)) = 0 := by
    have := congrArg Subtype.val h
    rw [coe_neg_sphere] at this
    exact eq_zero_of_eq_neg this
  have := mem_sphere_zero_iff_norm.1 (L.h (vertex L.K w)).2
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- No face of `L` is fixed by `ν`: its barycenter would be fixed by `x ↦ -x`. -/
theorem image_nu_ne [LinearOrder W] [Fintype W] {s : Finset W} (hs : s ∈ L.K)
    (hne : s.Nonempty) : s.image L.ν ≠ s := by
  classical
  intro hsν
  let b : L.K.Realization := ⟨bary s, bary_mem L.K hs hne⟩
  have hinj : Injective L.ν := fun a c h => by rw [← L.nu_nu a, ← L.nu_nu c, h]
  have hmem : ∀ w, L.ν w ∈ s ↔ w ∈ s := fun w => by
    constructor
    · intro h
      rw [← L.nu_nu w, ← hsν]
      exact Finset.mem_image_of_mem _ h
    · intro h
      rw [← hsν]
      exact Finset.mem_image_of_mem _ h
  have hb : Finsupp.mapDomain L.ν b.1 = b.1 := by
    ext w
    conv_lhs => rw [← L.nu_nu w]
    rw [Finsupp.mapDomain_apply_of_injective hinj]
    simp only [b, bary, Finsupp.coe_equivFunOnFinite_symm, hmem]
    congr 1
  have h := L.equivariant b b hb.symm
  have h0 : (L.h b : EuclideanSpace ℝ (Fin n)) = 0 := by
    have := congrArg Subtype.val h
    rw [coe_neg_sphere] at this
    exact eq_zero_of_eq_neg this
  have := mem_sphere_zero_iff_norm.1 (L.h b).2
  rw [h0, norm_zero] at this
  exact zero_ne_one this

section CS

attribute [local instance] Classical.decEq

/-- A `SphereTriangulation (d + 1)` is a centrally symmetric triangulation of `Sᵈ`
(`TopComb.CSTriangulation`), indexed by the dimension of the sphere instead of the ambient space. -/
def toCSTriangulation {d : ℕ} (L : SphereTriangulation (d + 1) W) : CSTriangulation d W where
  K := L.K
  ι := ⟨L.ν, fun σ hσ => by convert L.map_faces σ hσ⟩
  h := L.h
  equivariant x := L.equivariant x _
    (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x)

/-- A centrally symmetric triangulation of `Sᵈ` as a `SphereTriangulation (d + 1)`. -/
def ofCSTriangulation {d : ℕ} (T : CSTriangulation d W) : SphereTriangulation (d + 1) W where
  K := T.K
  h := T.h
  ν := T.ι
  map_faces σ hσ := by convert T.ι.map_face' hσ
  equivariant p q hq := by
    have : q = T.ι.realizationMap p := Subtype.ext (by
      rw [hq, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val])
    rw [this, T.equivariant]

end CS

/-- The faces of `L` have at most `n` vertices (`TopComb.CSTriangulation.card_le`). -/
theorem card_le {m : ℕ} (L : SphereTriangulation (m + 1) W) {s : Finset W} (hs : s ∈ L.K) :
    #s ≤ m + 1 :=
  L.toCSTriangulation.card_le hs

/-- A triangulated sphere has finitely many vertices. -/
theorem finite_vertices (L : SphereTriangulation n W) : Finite W :=
  (compactSpace_realization_iff_finite L.K).mp L.h.symm.compactSpace

end SphereTriangulation

namespace DegreeModTwo

/-! ### Parts (i)–(iii) for chains -/

/-- The faces of `L` and the empty face. -/
def cx {W : Type*} (L : AbstractSimplicialComplex W) : Set (Finset W) := {s | s = ∅ ∨ s ∈ L}

theorem cx_down {W : Type*} (L : AbstractSimplicialComplex W) :
    ∀ s ∈ cx L, ∀ t ⊆ s, t ∈ cx L := by
  rintro s (rfl | hs) t ht
  · exact Or.inl (Finset.subset_empty.1 ht)
  · by_cases h : t = ∅
    · exact Or.inl h
    · exact Or.inr ((L.isRelLowerSet_faces hs).2 ht (Finset.nonempty_iff_ne_empty.2 h))

section Core

variable {V W : Type*} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]

omit [LinearOrder V] in
theorem faceChain_eq_one {S : PreAbstractSimplicialComplex V} {j : ℕ} {s : Finset V}
    (hs : faceChain S j s ≠ 0) : faceChain S j s = 1 := by
  classical
  rw [faceChain_apply] at hs ⊢
  split_ifs at hs ⊢
  · rfl
  · exact absurd rfl hs

omit [LinearOrder V] [Fintype W] in
/-- The coefficients of `f#` of the boundary chain count preimages. -/
theorem pushTwo_faceChain_apply {n : ℕ} (T : BallTriangulation n V) (f : V → W) {τ : Finset W}
    (hτ : #τ = n) : pushTwo f (faceChain T.boundary n) τ = (preimageCount T f τ : ZMod 2) := by
  classical
  rw [pushTwo_apply, preimageCount]
  have hset : {σ : Finset V | σ ∈ T.boundary ∧ #σ = n ∧ σ.image f = τ} =
      ↑((faceChain T.boundary n).support.filter fun s => s.image f = τ ∧ #s = #τ) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finsupp.mem_support_iff, faceChain_apply,
      hτ]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by simp [h1, h2], h3, h2⟩
    · rintro ⟨h1, h3, h2⟩
      split_ifs at h1 with h
      · exact ⟨h.1, h2, h3⟩
      · exact absurd rfl h1
  rw [hset, Set.ncard_coe_finset, Finset.sum_congr rfl fun s hs => faceChain_eq_one
    (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hs).1), Finset.sum_const, nsmul_eq_mul,
    mul_one]

omit [LinearOrder V] [Fintype W] in
/-- `f#` of a chain of faces mapped into `L` is a chain of `L`. -/
theorem supp_pushTwo {Q : PreAbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {f : V → W} (hf : ∀ σ ∈ Q, σ.image f ∈ L) (j : ℕ) :
    supp (ZMod 2) (cx L) j (pushTwo f (faceChain Q j)) := by
  classical
  rw [supp_iff]
  intro t ht
  rw [pushTwo_apply] at ht
  obtain ⟨s, hs, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  simp only [Finset.mem_filter, Finsupp.mem_support_iff, faceChain_apply] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  split_ifs at h1 with h
  · exact ⟨Or.inr (h2 ▸ hf s h.1), h3 ▸ h.2⟩
  · exact absurd rfl h1

/-- `∂` of the top chain of a triangulated `Bⁿ` is the top chain of its boundary. -/
theorem bd_faceChain_K {m : ℕ} (T : BallTriangulation (m + 1) V) :
    bd (ZMod 2) (faceChain T.K.toPreAbstractSimplicialComplex (m + 2)) =
      faceChain T.boundary (m + 1) := by
  let e : {x : T.K.Realization // x.1.support ∈ T.K.toPreAbstractSimplicialComplex} ≃ₜ
      T.K.Realization :=
    (Homeomorph.setCongr (s := {x : T.K.Realization | x.1.support ∈
      T.K.toPreAbstractSimplicialComplex}) (t := Set.univ)
      (Set.eq_univ_of_forall (support_mem T.K))).trans (Homeomorph.Set.univ _)
  exact BallCycles.bd_faceChain_ball T.boundary_le le_rfl (e.trans T.h)
    fun x => T.norm_eq_one_iff x.1

theorem bd_faceChain_boundary {m : ℕ} (T : BallTriangulation (m + 1) V) :
    bd (ZMod 2) (faceChain T.boundary (m + 1)) = 0 := by
  rw [← bd_faceChain_K, bd_bd]

omit [LinearOrder W] in
theorem card_le_two (L : SphereTriangulation 1 W) : Fintype.card W ≤ 2 := by
  classical
  let y : W → EuclideanSpace ℝ (Fin 1) := fun w => L.h (vertex L.K w)
  have hy : ∀ w, y w 0 = 1 ∨ y w 0 = -1 := fun w => by
    have h1 := mem_sphere_zero_iff_norm.1 (L.h (vertex L.K w)).2
    have h2 := EuclideanSpace.real_norm_sq_eq (y w)
    rw [show ‖y w‖ = 1 from h1, Fin.sum_univ_one] at h2
    have : (y w 0 - 1) * (y w 0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  let g : W → Bool := fun w => decide (0 < y w 0)
  have hg : Injective g := fun w w' hww => by
    have h0 : y w 0 = y w' 0 := by
      simp only [g, decide_eq_decide] at hww
      rcases hy w with h | h <;> rcases hy w' with h' | h' <;> rw [h, h'] at hww ⊢ <;>
        norm_num at hww
    have : y w = y w' := by
      ext j
      rw [Subsingleton.elim j 0, h0]
    exact vertex_injective L.K (L.h.injective (Subtype.ext this))
  simpa using Fintype.card_le_of_injective g hg

/-- **Part (i), for chains**: `f#` of the sum of the `(n - 1)`-simplices of `K` is `0` or the sum
of all `(n - 1)`-simplices of `L`. -/
theorem pushTwo_eq_zero_or {m : ℕ} (T : BallTriangulation (m + 1) V)
    (L : SphereTriangulation (m + 1) W) (f : V → W) (hf : ∀ σ ∈ T.boundary, σ.image f ∈ L.K) :
    pushTwo f (faceChain T.boundary (m + 1)) = 0 ∨
      pushTwo f (faceChain T.boundary (m + 1)) = topChain L.K (m + 1) := by
  classical
  set C := pushTwo f (faceChain T.boundary (m + 1)) with hCdef
  have hsupp : supp (ZMod 2) (cx L.K) (m + 1) C := supp_pushTwo hf _
  have hbd : bd (ZMod 2) C = 0 := by
    rw [hCdef, bd_pushTwo, bd_faceChain_boundary, map_zero]
  rcases m with _ | m
  · -- `n = 1`: `L` has at most two vertices, and `C` an even number of them
    by_cases hC : C = 0
    · exact Or.inl hC
    right
    obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hC
    obtain ⟨htL, htc⟩ := (supp_iff _).1 hsupp t ht
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 htc
    have h0 : ∑ v, C {v} = 0 := by
      have := congrArg (fun c => c ∅) hbd
      simpa [BallCycles.bd_apply_zmodTwo] using this
    obtain ⟨w', hw'w, hw'⟩ : ∃ w', w' ≠ w ∧ C {w'} ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [Finset.sum_eq_single w (fun b _ hb => hno b hb) (by simp)] at h0
      exact ht h0
    have hall : ∀ x, x = w ∨ x = w' := by
      have hsub : ({w, w'} : Finset W) = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by
          rw [Finset.card_pair hw'w.symm]
          exact card_le_two L))
      intro x
      have := hsub ▸ Finset.mem_univ x
      simpa using this
    ext σ
    rw [topChain_apply]
    split_ifs with hσ
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hσ.2
      have hx : C {x} ≠ 0 := by rcases hall x with rfl | rfl <;> assumption
      generalize C {x} = a at hx
      revert a
      decide
    · by_contra hne
      obtain ⟨h1, h2⟩ := (supp_iff _).1 hsupp σ hne
      rcases h1 with h1 | h1
      · simp [h1] at h2
      · exact hσ ⟨h1, h2⟩
  · refine eq_zero_or_eq_topChain L.h ?_ hbd
    rw [supp_iff] at hsupp ⊢
    intro s hs
    obtain ⟨h1, h2⟩ := hsupp s hs
    rcases h1 with h1 | h1
    · simp [h1] at h2
    · exact ⟨h1, h2⟩

omit [Fintype W] in
/-- **Part (ii), for chains**: if `f` extends simplicially to `T`, `f#` of the sum of the
`(n - 1)`-simplices of `K` is `0`. -/
theorem pushTwo_eq_zero {m : ℕ} (T : BallTriangulation (m + 1) V)
    (L : SphereTriangulation (m + 1) W) (f : V → W) (hf : ∀ σ ∈ T.K, σ.image f ∈ L.K) :
    pushTwo f (faceChain T.boundary (m + 1)) = 0 := by
  classical
  rw [← bd_faceChain_K, ← bd_pushTwo]
  have : pushTwo f (faceChain T.K.toPreAbstractSimplicialComplex (m + 2)) = 0 := by
    ext t
    by_contra ht
    obtain ⟨h1, h2⟩ := (supp_iff _).1 (supp_pushTwo (L := L.K) (fun σ hσ => hf σ hσ) _) t ht
    rcases h1 with h1 | h1
    · simp [h1] at h2
    · have := L.card_le h1
      omega
  rw [this, map_zero]

/-- **Part (iii), for chains**: if `f` is antipodal, `f#` of the sum of the `(n - 1)`-simplices
of `K` is the sum of all `(n - 1)`-simplices of `L`. -/
theorem pushTwo_eq_topChain {m : ℕ} (T : HemisphereTriangulation (m + 1) V)
    (L : SphereTriangulation (m + 1) W) (f : V → W) (hf : ∀ σ ∈ T.boundary, σ.image f ∈ L.K)
    (hanti : ∀ v, {v} ∈ T.boundary → f (T.ν v) = L.ν (f v)) :
    pushTwo f (faceChain T.boundary (m + 1)) = topChain L.K (m + 1) := by
  rcases pushTwo_eq_zero_or T.toBallTriangulation L f hf with h0 | h1
  · exfalso
    obtain ⟨u, hu⟩ := T.exists_P_zero
    have hP0 : faceChain (T.P 0) 1 = Finsupp.single {u} 1 := by
      classical
      ext σ
      rw [faceChain_apply, Finsupp.single_apply]
      by_cases hσ : σ = {u}
      · simp [hσ, hu]
      · simp [hσ, hu, Ne.symm hσ]
    refine false_of_chains L.nu_nu L.nu_ne (S := cx L.K) (cx_down L.K) ?_
      (n := m + 1) (Nat.succ_pos m) (fun k => pushTwo f (faceChain (T.P k) (k + 1)))
      (fun k => pushTwo f (faceChain (T.N k) (k + 1))) ?_ ?_ ?_ ?_ (f u) ?_
    · rintro s (rfl | hs) hne
      · exact absurd hne (by simp)
      · exact L.image_nu_ne hs hne
    · intro k hk
      exact supp_pushTwo (fun σ hσ => hf σ (T.P_le_boundary hk hσ)) (k + 1)
    · intro j hj
      rw [bd_pushTwo, (T.bd_faceChain_P_N hj).1, T.faceChain_sup (by omega), map_add]
    · intro k hk
      rw [pushTwo_comp, ← HemisphereTriangulation.pushTwo_faceChain (Q₁ := T.P k) (Q₂ := T.N k) T.ν
        (fun σ hσ => fun v hv => T.nu_nu_of_mem (T.P_le_boundary hk hσ) hv)
        (fun σ hσ => fun v hv => T.nu_nu_of_mem (T.N_le_boundary hk hσ) hv)
        (fun σ hσ => T.image_nu_mem (ε := 1) (T.P_le_boundary hk)
          (fun p hp => (T.mem_P k hk p).2 hp) (fun p hp => (T.mem_N k hk p).1 hp) hσ)
        (fun σ hσ => T.image_nu_mem (ε := -1) (T.N_le_boundary hk)
          (fun p hp => (T.mem_N k hk p).2 hp)
          (fun p hp => (T.mem_P k hk p).1 (by rwa [neg_neg] at hp)) hσ) (k + 1), pushTwo_comp]
      refine pushTwo_congr fun σ hσ v hv => ?_
      have hσP : σ ∈ T.P k := by
        rw [faceChain_apply] at hσ
        split_ifs at hσ with h
        · exact h.1
        · exact absurd rfl hσ
      exact (hanti v ((T.boundary.isRelLowerSet_faces (T.P_le_boundary hk hσP)).2
        (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))).symm
    · simp only [Nat.add_sub_cancel]
      rw [← map_add, ← T.faceChain_boundary, h0]
    · rw [hP0, pushTwo_single, pushFace_of_injOn (by simp), Finset.image_singleton, one_smul]
  · exact h1

end Core

/-! ### Proposition 2.4.1 -/

section Main

variable {n : ℕ} {V W : Type*} [DecidableEq W]

/-- **Proposition 2.4.1(i)** of J. Matoušek, *Using the Borsuk–Ulam Theorem*: for a simplicial
map `f` of the boundary `K` of a triangulated `Bⁿ` into a triangulated `Sⁿ⁻¹`, either every
`(n - 1)`-simplex of `L` has an even number of preimages, or every one has an odd number. -/
theorem even_or_odd (T : BallTriangulation n V) (L : SphereTriangulation n W) (f : V → W)
    (hf : ∀ σ ∈ T.boundary, σ.image f ∈ L.K) :
    (∀ τ ∈ L.K, #τ = n → Even (preimageCount T f τ)) ∨
      (∀ τ ∈ L.K, #τ = n → Odd (preimageCount T f τ)) := by
  rcases n with _ | m
  · refine Or.inl fun τ hτ hc => absurd (L.K.isRelLowerSet_faces hτ).1 ?_
    rw [Finset.card_eq_zero.1 hc]
    simp
  have := T.finite_vertices
  have := L.finite_vertices
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have hcount : ∀ τ : Finset W, #τ = m + 1 →
      pushTwo f (faceChain T.boundary (m + 1)) τ = (preimageCount T f τ : ZMod 2) :=
    fun τ hτ => by convert pushTwo_faceChain_apply T f hτ
  rcases pushTwo_eq_zero_or T L f (fun σ hσ => by convert hf σ hσ) with h | h
  · refine Or.inl fun τ _ hc => ZMod.natCast_eq_zero_iff_even.1 ?_
    rw [← hcount τ hc, h, Finsupp.coe_zero, Pi.zero_apply]
  · refine Or.inr fun τ hτ hc => ZMod.natCast_eq_one_iff_odd.1 ?_
    rw [← hcount τ hc, h, topChain_apply]
    simp [hτ, hc]

/-- **Proposition 2.4.1(ii)**: if `f̄` is a simplicial map of the triangulated `Bⁿ` into a
triangulated `Sⁿ⁻¹`, every `(n - 1)`-simplex of `L` has an even number of preimages under the
restriction of `f̄` to the boundary. -/
theorem even_of_extends (T : BallTriangulation n V) (L : SphereTriangulation n W) (f : V → W)
    (hf : ∀ σ ∈ T.K, σ.image f ∈ L.K) :
    ∀ τ ∈ L.K, #τ = n → Even (preimageCount T f τ) := by
  rcases n with _ | m
  · intro τ hτ hc
    refine absurd (L.K.isRelLowerSet_faces hτ).1 ?_
    rw [Finset.card_eq_zero.1 hc]
    simp
  have := T.finite_vertices
  have := L.finite_vertices
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  intro τ _ hc
  refine ZMod.natCast_eq_zero_iff_even.1 ?_
  have := pushTwo_faceChain_apply T f hc
  rw [pushTwo_eq_zero T L f (fun σ hσ => by convert hf σ hσ), Finsupp.coe_zero,
    Pi.zero_apply] at this
  convert this.symm

/-- **Proposition 2.4.1(iii)**: if `f` is an antipodal simplicial map of the boundary of a
triangulated `Bⁿ` respecting the hemispheres into a triangulated `Sⁿ⁻¹`, every `(n - 1)`-simplex
of `L` has an odd number of preimages. -/
theorem odd_of_antipodal (T : HemisphereTriangulation n V) (L : SphereTriangulation n W)
    (f : V → W) (hf : ∀ σ ∈ T.boundary, σ.image f ∈ L.K)
    (hanti : ∀ v, {v} ∈ T.boundary → f (T.ν v) = L.ν (f v)) :
    ∀ τ ∈ L.K, #τ = n → Odd (preimageCount T.toBallTriangulation f τ) := by
  rcases n with _ | m
  · intro τ hτ hc
    refine absurd (L.K.isRelLowerSet_faces hτ).1 ?_
    rw [Finset.card_eq_zero.1 hc]
    simp
  have := T.finite_vertices
  have := L.finite_vertices
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  intro τ hτ hc
  refine ZMod.natCast_eq_one_iff_odd.1 ?_
  have := pushTwo_faceChain_apply T.toBallTriangulation f hc
  rw [pushTwo_eq_topChain T L f (fun σ hσ => by convert hf σ hσ) hanti, topChain_apply] at this
  simp only [hτ, hc, and_self, ↓reduceIte] at this
  convert this.symm

end Main

end DegreeModTwo

end TopComb
