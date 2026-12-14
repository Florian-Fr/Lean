module

public import TopComb.PL.StrongGP
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public section

/-!
# Codimension two: self-intersections and generic paths

Foundations for the PL proof of [paper, Thm. 6.1].

* `DimLE` calculus: finite unions, affine images, subsets of one affine subspace.
* `selfInt K f σ`: the self-intersection set `SI(f) ∩ σ` (points of the face `σ` with a second
  preimage in `|K|`). If `f` is strongly in general position and the faces of `K` have dimension
  `≤ d - 2`, then `SI(f) ∩ σ` has codimension at least two in `σ`
  (`IsStrongGP.dimLE_selfInt`). The paper uses this in Step 1 of the proof of Thm. 6.1 ("since
  `SI(f) ∩ relint(σ₁)` has codimension at least 2 in `relint(σ₁)`").
* `exists_mem_forall_not_mem`: a set that is relatively open along the directions `W` is not
  covered by finitely many affine subspaces whose directions do not contain `W`. This needs no
  measure theory: a vector space over an infinite field is not a finite union of proper
  subspaces (`Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt`).
* `exists_two_segment_avoiding`: two points `a`, `b` are joined by a path of two segments
  `a → c → b`, with `c` in a relatively open set `O`, that meets a set of codimension `≥ 2` at
  most in its endpoints. For `c` outside the cones from `a` and from `b` over the affine
  subspaces covering the set, the half-open segments miss it.
* `exists_path_openFace`, `IsStrongGP.exists_path_selfInt`: the paths `θ₊` of the paper. For two
  points of an open face `σ` there is such a path inside `relint σ` avoiding `SI(f)` except at
  its endpoints.
-/

noncomputable section

open Finset Module

namespace TopComb

variable {N d : ℕ}

/-! ### Calculus of `DimLE` -/

section DimLE

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A subset of one affine subspace of dimension `≤ k` has dimension `≤ k`. -/
theorem dimLE_of_subset {S : Set E} {P : AffineSubspace ℝ E} (hSP : S ⊆ P) {k : ℤ}
    (hk : (finrank ℝ P.direction : ℤ) ≤ k) : DimLE S k :=
  ⟨1, fun _ => P, fun _ hz => Set.mem_iUnion.2 ⟨0, hSP hz⟩, fun _ => hk⟩

theorem DimLE.union {S T : Set E} {k : ℤ} (hS : DimLE S k) (hT : DimLE T k) :
    DimLE (S ∪ T) k := by
  obtain ⟨n, P, hSP, hP⟩ := hS
  obtain ⟨m, Q, hTQ, hQ⟩ := hT
  refine ⟨n + m, Fin.append P Q, ?_, fun i => ?_⟩
  · rintro z (hz | hz)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hSP hz)
      exact Set.mem_iUnion.2 ⟨Fin.castAdd m i, by simpa using hi⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hTQ hz)
      exact Set.mem_iUnion.2 ⟨Fin.natAdd n i, by simpa using hi⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hP i
    | right i => rw [Fin.append_right]; exact hQ i

/-- A finite union of sets of dimension `≤ k` has dimension `≤ k`. -/
theorem DimLE.biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {S : ι → Set E} {k : ℤ}
    (h : ∀ i ∈ s, DimLE (S i) k) : DimLE (⋃ i ∈ s, S i) k := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using dimLE_empty k
  | @insert a s _ _ ih =>
    rw [Set.biUnion_insert]
    exact (h a (Set.mem_insert _ _)).union (ih fun i hi => h i (Set.mem_insert_of_mem _ hi))

/-- Affine images do not raise the dimension. -/
theorem DimLE.image [FiniteDimensional ℝ E] {S : Set E} {k : ℤ} (h : DimLE S k)
    (φ : E →ᵃ[ℝ] F) : DimLE (φ '' S) k := by
  obtain ⟨n, P, hSP, hP⟩ := h
  refine ⟨n, fun i => (P i).map φ, ?_, fun i => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hSP hz)
    exact Set.mem_iUnion.2 ⟨i, AffineSubspace.mem_map.2 ⟨z, hi, rfl⟩⟩
  · rw [AffineSubspace.map_direction]
    exact le_trans (by exact_mod_cast Submodule.finrank_map_le _ _) (hP i)

end DimLE

/-! ### The self-intersection set has codimension two -/

/-- The self-intersection set `SI(f) ∩ σ`: points of the face `σ` with a second preimage in
`|K|`. -/
def selfInt (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Finset (Fin (N + 1))) :
    Set (Fin (N + 1) → ℝ) :=
  {p | p ∈ face σ ∧ ∃ q ∈ K.space, q ≠ p ∧ f q = f p}

/-- **`SI(f) ∩ σ` has codimension `≥ 2` in `σ`.** If `f` is strongly in general position and all
faces of `K` have dimension `≤ d - 2`, then `SI(f) ∩ σ` lies in finitely many affine subspaces of
dimension `≤ dim σ - 2`: it is covered by the projections of the double-point sets
`coinSet f (σ, τ)`, of dimension `≤ dim σ + dim τ - d`. -/
theorem IsStrongGP.dimLE_selfInt {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsStrongGP K f) (hK : ∀ τ ∈ K.faces, #τ + 1 ≤ d) {σ : Finset (Fin (N + 1))}
    (hσ : σ ∈ K.faces) : DimLE (selfInt K f σ) ((#σ : ℤ) - 3) := by
  let π : (Fin 2 → Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin (N + 1) → ℝ) 0).toAffineMap
  have hsub : selfInt K f σ ⊆ ⋃ τ ∈ K.faces, π '' coinSet f ![σ, τ] := by
    rintro p ⟨hp, q, hq, hqp, hfq⟩
    refine Set.mem_biUnion (x := supp q) hq.2.2 ⟨![p, q], ⟨fun j => ?_, fun i j hij => ?_,
      fun i j => ?_⟩, rfl⟩
    · fin_cases j
      · exact hp
      · exact mem_face_supp ⟨hq.1, hq.2.1⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij.symm (by simpa using hqp)
      · exact absurd hij (by simpa using hqp)
      · rfl
    · fin_cases i <;> fin_cases j <;> simp [hfq]
  refine DimLE.mono (DimLE.biUnion K.faces.toFinite fun τ hτ => ?_) hsub le_rfl
  have hρ : ∀ j, (![σ, τ] : Fin 2 → Finset (Fin (N + 1))) j ∈ K.faces := by
    intro j
    fin_cases j
    · exact hσ
    · exact hτ
  refine ((hf 2 _ le_rfl hρ).image π).mono subset_rfl ?_
  have hτd : (#τ : ℤ) + 1 ≤ d := by exact_mod_cast hK τ hτ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linarith

/-! ### Avoiding finitely many affine subspaces -/

section Generic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Generic points.** Let `O` contain the points `c₀ + t • v`, `0 < t < ε(v)`, for every
direction `v ∈ W`. Then `O` is not covered by finitely many affine subspaces `Qᵢ` with
`W ⊄ direction Qᵢ`. Take `v ∈ W` outside all `direction Qᵢ`; an affine subspace containing two
points of the ray `c₀ + t • v` contains its direction `v`. -/
theorem exists_mem_forall_not_mem {O : Set E} {W : Submodule ℝ E} {c₀ : E}
    (hO : ∀ v ∈ W, ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, c₀ + t • v ∈ O)
    {n : ℕ} (Q : Fin n → AffineSubspace ℝ E) (hQ : ∀ i, ¬ W ≤ (Q i).direction) :
    ∃ c ∈ O, ∀ i, c ∉ Q i := by
  obtain ⟨w, hw⟩ : ∃ w : W, ∀ i, (w : E) ∉ (Q i).direction := by
    have hss := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (K := ℝ)
      (Finset.univ : Finset (Fin n)) (fun i => (Q i).direction.comap W.subtype)
      (fun i h => hQ i fun x hx => by
        have : (⟨x, hx⟩ : W) ∈ (Q i).direction.comap W.subtype := h ▸ Submodule.mem_top
        simpa using this)
      (by simp [ENat.card_eq_top_of_infinite])
    obtain ⟨w, -, hw⟩ := Set.exists_of_ssubset hss
    exact ⟨w, fun i hi => hw (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ i))
      (by simpa using hi))⟩
  obtain ⟨ε, hε, hεO⟩ := hO w w.2
  by_contra hcon
  push Not at hcon
  have : Nonempty (Fin n) :=
    ⟨(hcon _ (hεO (ε / 2) ⟨by linarith, by linarith⟩)).choose⟩
  choose! idx hidx using hcon
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, heq⟩ := (Set.Ioo_infinite hε).exists_ne_map_eq_of_mapsTo
    (f := fun t => idx (c₀ + t • (w : E))) (Set.mapsTo_univ _ _) Set.finite_univ
  have h₁ := hidx _ (hεO t₁ ht₁)
  have h₂ := hidx _ (hεO t₂ ht₂)
  rw [show idx (c₀ + t₁ • (w : E)) = idx (c₀ + t₂ • (w : E)) from heq] at h₁
  have hv := AffineSubspace.vsub_mem_direction h₁ h₂
  have hv' : (t₁ - t₂) • (w : E) ∈ (Q (idx (c₀ + t₂ • (w : E)))).direction := by
    convert hv using 1
    rw [vsub_eq_sub, sub_smul]
    abel
  have := (Q (idx (c₀ + t₂ • (w : E)))).direction.smul_mem (t₁ - t₂)⁻¹ hv'
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
  exact hw _ this

/-- The affine span of a point and an affine subspace has dimension at most one more. -/
theorem finrank_direction_affineSpan_insert_le [FiniteDimensional ℝ E] (e : E)
    (P : AffineSubspace ℝ E) :
    finrank ℝ (affineSpan ℝ (insert e (P : Set E))).direction ≤ finrank ℝ P.direction + 1 := by
  rcases (P : Set E).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [he, insert_empty_eq, direction_affineSpan, vectorSpan_singleton, finrank_bot]
    omega
  · rw [AffineSubspace.direction_affineSpan_insert hp]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    rw [add_comm]
    gcongr
    exact (finrank_span_le_card _).trans (by simp)

/-- **Generic two-segment paths.** Let `O` be relatively open along `W` at `c₀`, and let `S` have
codimension `≥ 2` relative to `W` (`dim S + 2 ≤ dim W`). For any two points `a`, `b` there is
`c ∈ O` such that the segments `a → c` and `c → b` meet `S` at most in `a` and `b`. -/
theorem exists_two_segment_avoiding [FiniteDimensional ℝ E] {O : Set E} {W : Submodule ℝ E}
    {c₀ : E} (hO : ∀ v ∈ W, ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, c₀ + t • v ∈ O)
    {S : Set E} {k : ℤ} (hS : DimLE S k) (hk : k + 2 ≤ finrank ℝ W) (a b : E) :
    ∃ c ∈ O, (∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ S) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ S := by
  obtain ⟨n, P, hSP, hP⟩ := hS
  have hdim : ∀ (e : E) (j : Fin n), ¬ W ≤ (affineSpan ℝ (insert e (P j : Set E))).direction := by
    intro e j hW
    have h1 := Submodule.finrank_mono hW
    have h2 := finrank_direction_affineSpan_insert_le e (P j)
    have h3 := hP j
    have h4 : (finrank ℝ W : ℤ) ≤ finrank ℝ (P j).direction + 1 := by exact_mod_cast h1.trans h2
    omega
  -- the cones from `a` and from `b` over the subspaces covering `S`
  let Q : Fin (n + n) → AffineSubspace ℝ E :=
    Fin.append (fun j => affineSpan ℝ (insert a (P j : Set E)))
      (fun j => affineSpan ℝ (insert b (P j : Set E)))
  have hQa : ∀ j, Q (Fin.castAdd n j) = affineSpan ℝ (insert a (P j : Set E)) := fun j =>
    Fin.append_left _ _ _
  have hQb : ∀ j, Q (Fin.natAdd n j) = affineSpan ℝ (insert b (P j : Set E)) := fun j =>
    Fin.append_right _ _ _
  have hQ : ∀ i, ¬ W ≤ (Q i).direction := by
    intro i
    induction i using Fin.addCases with
    | left j => rw [hQa]; exact hdim a j
    | right j => rw [hQb]; exact hdim b j
  obtain ⟨c, hcO, hc⟩ := exists_mem_forall_not_mem hO Q hQ
  -- a point of `S` on the segment from `e` to `c` puts `c` into a cone from `e`
  have hcone : ∀ (e : E) (t : ℝ), 0 < t → ∀ j, AffineMap.lineMap e c t ∈ P j →
      c ∈ affineSpan ℝ (insert e (P j : Set E)) := by
    intro e t ht j hj
    have hmem : AffineMap.lineMap e (AffineMap.lineMap e c t) t⁻¹ ∈
        affineSpan ℝ (insert e (P j : Set E)) :=
      AffineMap.lineMap_mem _ (subset_affineSpan _ _ (Set.mem_insert _ _))
        (subset_affineSpan _ _ (Set.mem_insert_of_mem _ hj))
    convert hmem using 1
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_add_cancel]
  refine ⟨c, hcO, fun t ht hS' => ?_, fun t ht hS' => ?_⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hSP hS')
    exact hc (Fin.castAdd n j) (by rw [hQa]; exact hcone a t ht.1 j hj)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hSP hS')
    rw [← AffineMap.lineMap_apply_one_sub] at hj
    exact hc (Fin.natAdd n j) (by rw [hQb]; exact hcone b (1 - t) (by linarith [ht.2]) j hj)

end Generic

/-! ### Paths in open faces -/

/-- The linear conditions cutting out the directions of the face `σ`: the coordinate sum, and the
coordinates off `σ`. -/
def faceDirMap (σ : Finset (Fin (N + 1))) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ × ((σᶜ : Finset (Fin (N + 1))) → ℝ) :=
  LinearMap.prod (∑ v, LinearMap.proj v)
    (LinearMap.pi fun u : (σᶜ : Finset (Fin (N + 1))) => LinearMap.proj (u : Fin (N + 1)))

/-- The directions of the face `σ`: vectors with coordinate sum `0` that vanish off `σ`. -/
def faceDir (σ : Finset (Fin (N + 1))) : Submodule ℝ (Fin (N + 1) → ℝ) :=
  LinearMap.ker (faceDirMap σ)

theorem mem_faceDir {σ : Finset (Fin (N + 1))} {v : Fin (N + 1) → ℝ} :
    v ∈ faceDir σ ↔ ∑ u, v u = 0 ∧ ∀ u ∉ σ, v u = 0 := by
  change faceDirMap σ v = 0 ↔ _
  have h1 : (faceDirMap σ v).1 = ∑ u, v u := by simp [faceDirMap]
  have h2 : ∀ u : (σᶜ : Finset (Fin (N + 1))), (faceDirMap σ v).2 u = v u := fun u => by
    simp [faceDirMap]
  rw [Prod.ext_iff, h1, funext_iff]
  simp [h2]

/-- The face `σ` has `dim σ = #σ - 1` independent directions. -/
theorem le_finrank_faceDir (σ : Finset (Fin (N + 1))) :
    (#σ : ℤ) - 1 ≤ finrank ℝ (faceDir σ) := by
  have h := LinearMap.finrank_range_add_finrank_ker (faceDirMap σ)
  have hr : finrank ℝ (LinearMap.range (faceDirMap σ)) ≤ 1 + (N + 1 - #σ) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  have hσ : #σ ≤ N + 1 := by simpa using Finset.card_le_univ σ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change (#σ : ℤ) - 1 ≤ finrank ℝ (LinearMap.ker (faceDirMap σ))
  omega

theorem pos_of_mem_openFace {σ : Finset (Fin (N + 1))} {z : Fin (N + 1) → ℝ}
    (hz : z ∈ openFace σ) {u : Fin (N + 1)} (hu : u ∈ σ) : 0 < z u := by
  have h : u ∈ supp z := by rw [hz.2]; exact hu
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (hz.1.1 u) (Ne.symm h)

theorem eq_zero_of_mem_openFace {σ : Finset (Fin (N + 1))} {z : Fin (N + 1) → ℝ}
    (hz : z ∈ openFace σ) {u : Fin (N + 1)} (hu : u ∉ σ) : z u = 0 := by
  by_contra h
  exact hu (by rw [← hz.2]; simpa [supp] using h)

/-- A point of `Δ_N` whose coordinates are positive on `σ` and zero off `σ` lies in `relint σ`. -/
theorem mem_openFace_of_pos {σ : Finset (Fin (N + 1))} {z : Fin (N + 1) → ℝ}
    (hpos : ∀ u ∈ σ, 0 < z u) (hzero : ∀ u ∉ σ, z u = 0) (hsum : ∑ u, z u = 1) :
    z ∈ openFace σ := by
  refine ⟨⟨fun u => ?_, hsum⟩, ?_⟩
  · by_cases hu : u ∈ σ
    · exact (hpos u hu).le
    · exact (hzero u hu).ge
  · ext u
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu : u ∈ σ
    · simp only [hu, iff_true]
      exact (hpos u hu).ne'
    · simp [hu, hzero u hu]

/-- The open face `relint σ` is convex. -/
theorem convex_openFace (σ : Finset (Fin (N + 1))) : Convex ℝ (openFace σ) := by
  intro x hx y hy a b ha hb hab
  refine mem_openFace_of_pos (fun u hu => ?_) (fun u hu => ?_) ?_
  · have h1 := pos_of_mem_openFace hx hu
    have h2 := pos_of_mem_openFace hy hu
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb h2.le)
    · have hb' : b = 1 := by linarith
      rw [← ha', hb']
      simpa using h2
  · simp [eq_zero_of_mem_openFace hx hu, eq_zero_of_mem_openFace hy hu]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1.2, hy.1.2]
    linarith

/-- `relint σ` is relatively open along the directions of `σ`. -/
theorem exists_add_smul_mem_openFace {σ : Finset (Fin (N + 1))} {a : Fin (N + 1) → ℝ}
    (ha : a ∈ openFace σ) {v : Fin (N + 1) → ℝ} (hv : v ∈ faceDir σ) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, a + t • v ∈ openFace σ := by
  obtain ⟨hv0, hvσ⟩ := mem_faceDir.1 hv
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ u ∈ σ, 0 < a u + t * v u := by
    rw [Filter.eventually_all_finset]
    intro u hu
    have hc : Continuous fun t : ℝ => a u + t * v u := by fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.eventually (lt_mem_nhds (pos_of_mem_openFace ha hu))
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hlt := hεt (show dist t 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2)
  refine mem_openFace_of_pos (fun u hu => by simpa using hlt u hu) (fun u hu => ?_) ?_
  · simp [eq_zero_of_mem_openFace ha hu, hvσ u hu]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ha.1.2, hv0, mul_zero, add_zero]

/-- **Paths in an open face avoiding a codimension-2 set.** Two points `a`, `b` of `relint σ` are
joined by a path `a → c → b` of two segments in `relint σ` that meets a set `S` of dimension
`≤ dim σ - 2` at most in `a` and `b`. -/
theorem exists_path_openFace {σ : Finset (Fin (N + 1))} {S : Set (Fin (N + 1) → ℝ)}
    (hS : DimLE S ((#σ : ℤ) - 3)) {a b : Fin (N + 1) → ℝ} (ha : a ∈ openFace σ)
    (hb : b ∈ openFace σ) :
    ∃ c ∈ openFace σ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a c t ∈ openFace σ ∧
        AffineMap.lineMap c b t ∈ openFace σ) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ S) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ S := by
  obtain ⟨c, hc, hac, hcb⟩ := exists_two_segment_avoiding
    (fun v hv => exists_add_smul_mem_openFace ha hv) hS
    (by have := le_finrank_faceDir σ; omega) a b
  exact ⟨c, hc, fun t ht => ⟨(convex_openFace σ).lineMap_mem ha hc ht,
    (convex_openFace σ).lineMap_mem hc hb ht⟩, hac, hcb⟩

/-- **The paths `θ₊` of [paper, Thm. 6.1].** Let `f` be strongly in general position and let all
faces of `K` have dimension `≤ d - 2`. Two points `a`, `b` of `relint σ`, `σ ∈ K`, are joined by
a path `a → c → b` of two segments in `relint σ` that avoids the self-intersection set `SI(f)`
except possibly at `a` and `b`. -/
theorem IsStrongGP.exists_path_selfInt {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsStrongGP K f) (hK : ∀ τ ∈ K.faces, #τ + 1 ≤ d) {σ : Finset (Fin (N + 1))}
    (hσ : σ ∈ K.faces) {a b : Fin (N + 1) → ℝ} (ha : a ∈ openFace σ) (hb : b ∈ openFace σ) :
    ∃ c ∈ openFace σ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a c t ∈ openFace σ ∧
        AffineMap.lineMap c b t ∈ openFace σ) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ selfInt K f σ) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ selfInt K f σ :=
  exists_path_openFace (hf.dimLE_selfInt hK hσ) ha hb

end TopComb

end
