module

public import TopComb.Prescribable.Inputs
public import TopComb.Prescribable.TestMap
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Subcomplexes of `Δ_N`: faces, the space `|K|`, skeleta; the test map on `Π_r^{d₁,…,d_r}(K)`

* Faces: `isClosed_face`, `isCompact_face`, `face_nonempty`, `isCompact_Simplex`.
* The space of a complex: `Cx.face_subset_space`, `Cx.space_eq_biUnion`, `Cx.isClosed_space`,
  `Cx.full_space` (`|Δ_N| = Δ_N`); `exists_continuous_extension` (Tietze, for closed `A ⊆ ℝ^{N+1}`).
* Skeleta: `Cx.skel`, and `PiK_skel`: `Π_r^{d₁,…,d_r}(sk_k K) = Π_r^{d₁,…,d_r}(K)` if all `dᵢ ≤ k`.
* Permuting the dimension tuple: `PiK_tupAct_right`, `NoCoincidence.of_tupAct`.
* The test map on a complex: `isSrMap_testPi_PiK` (a map `|K| → ℝ^d` without `r`-fold coincidences
  of disjoint faces of dimensions `≤ dᵢ` gives an `𝔖_r`-map `Π_r^{d₁,…,d_r}(K) → W_r^{⊕d} ∖ 0`),
  with `mem_space_of_mem_PiK`, `continuousOn_testPi_PiK`, `exists_disjFaces_of_testPi_eq_zero_PiK`.

These were proved for arXiv:2612.02152 (`Results/Codim2.lean`, `Results/Codim3.lean`,
`Results/MWSplit.lean` of that formalization).
-/

noncomputable section

open Finset Filter Topology

namespace TopComb

variable {r N d : ℕ}

/-! ### Faces and the space of a complex -/

theorem isClosed_face (σ : Finset (Fin (N + 1))) : IsClosed (face σ) := by
  have h : face σ = Simplex N ∩ ⋂ v, ⋂ (_ : v ∉ σ), {x : Fin (N + 1) → ℝ | x v = 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨hx, fun v hv => notMem_supp.1 fun h => hv (hs h)⟩
    · rintro ⟨hx, h0⟩
      exact ⟨hx, fun v hv => Classical.byContradiction fun h => mem_supp.1 hv (h0 v h)⟩
  rw [h]
  exact (isClosed_Simplex N).inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply v) continuous_const)

theorem isCompact_Simplex (N : ℕ) : IsCompact (Simplex N) :=
  (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_Simplex N) fun _ hx v _ => ⟨hx.1 v, Simplex_le_one hx v⟩

theorem isCompact_face (σ : Finset (Fin (N + 1))) : IsCompact (face σ) :=
  (isCompact_Simplex N).of_isClosed_subset (isClosed_face σ) (face_subset_Simplex σ)

theorem face_nonempty {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) : (face σ).Nonempty := by
  obtain ⟨v, hv⟩ := hσ
  exact ⟨vertex v, vertex_mem_Simplex v, by rw [supp_vertex]; exact singleton_subset_iff.2 hv⟩

theorem Cx.face_subset_space (K : Cx N) {σ : Finset (Fin (N + 1))} (hσ : σ ∈ K.faces) :
    face σ ⊆ K.space := fun _ hx =>
  ⟨hx.1.1, hx.1.2, K.down_closed σ hσ _ hx.2 (supp_nonempty_of_mem_Simplex hx.1)⟩

theorem Cx.space_eq_biUnion (K : Cx N) : K.space = ⋃ σ ∈ K.faces, face σ := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    exact ⟨supp x, hx.2.2, ⟨hx.1, hx.2.1⟩, subset_rfl⟩
  · rintro ⟨σ, hσ, hx⟩
    exact K.face_subset_space hσ hx

theorem Cx.isClosed_space (K : Cx N) : IsClosed K.space := by
  rw [K.space_eq_biUnion]
  exact (Set.toFinite K.faces).isClosed_biUnion fun σ _ => isClosed_face σ

/-- A map continuous on a closed set `A ⊆ ℝ^{N+1}` agrees on `A` with a continuous map
`ℝ^{N+1} → ℝ^d` (Tietze). -/
theorem exists_continuous_extension {A : Set (Fin (N + 1) → ℝ)} (hA : IsClosed A)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f A) :
    ∃ F : (Fin (N + 1) → ℝ) → Fin d → ℝ, Continuous F ∧ Set.EqOn F f A := by
  let F : C(A, Fin d → ℝ) := ⟨A.domRestrict f, hf.domRestrict⟩
  obtain ⟨g, hg⟩ := F.exists_restrict_eq hA
  exact ⟨g, g.continuous, fun x hx => DFunLike.congr_fun hg ⟨x, hx⟩⟩

/-! ### Skeleta -/

/-- The `k`-skeleton `sk_k(K)`: the faces of `K` of dimension `≤ k`. -/
def Cx.skel (K : Cx N) (k : ℕ) : Cx N where
  faces := {σ | σ ∈ K.faces ∧ #σ ≤ k + 1}
  nonempty_of_mem σ h := K.nonempty_of_mem σ h.1
  down_closed σ h τ hτ hne := ⟨K.down_closed σ h.1 τ hτ hne, (card_le_card hτ).trans h.2⟩

/-- `Π_r^{d₁,…,d_r}(sk_k K) = Π_r^{d₁,…,d_r}(K)` if all `dᵢ ≤ k` [paper, proof of Thm. 7.1]. -/
theorem PiK_skel (K : Cx N) {dd : Fin r → ℕ} {k : ℕ} (hk : ∀ i, dd i ≤ k) :
    PiK (K.skel k) dd = PiK K dd := by
  ext x
  constructor
  · rintro ⟨hx, hK⟩
    exact ⟨hx, fun i => (hK i).1⟩
  · rintro ⟨hx, hK⟩
    obtain ⟨π, hπ⟩ := hx.2.2
    exact ⟨hx, fun i => ⟨hK i, (hπ i).trans (Nat.add_le_add_right (hk (π i)) 1)⟩⟩

/-! ### The full simplex as a complex -/

/-- `|Δ_N| = Δ_N`: every point of the simplex has nonempty support. -/
theorem Cx.full_space (N : ℕ) : (Cx.full N).space = Simplex N := by
  ext x
  exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, supp_nonempty_of_mem_Simplex hx⟩⟩

/-! ### Permuting the dimension tuple -/

/-- `Π_r^{dd}(K)` does not depend on the order of `dd`. -/
theorem PiK_tupAct_right (K : Cx N) (π : Equiv.Perm (Fin r)) (dd : Fin r → ℕ) :
    PiK K (tupAct π dd) = PiK K dd := by
  ext x
  simp only [PiK, PiSet, Set.mem_ofPred_eq, fits_tupAct_right_iff]

/-- Having no `r`-fold coincidences on faces of dimensions `≤ dᵢ` does not depend on the order
of `dd`. -/
theorem NoCoincidence.of_tupAct {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (π : Equiv.Perm (Fin r))
    (h : NoCoincidence K (tupAct π dd) f) : NoCoincidence K dd f := by
  intro σ hσ hK hm
  refine h (tupAct π σ)
    ⟨fun i => hσ.1 (π.symm i), fun i j hij => hσ.2 _ _ (π.symm.injective.ne hij)⟩
    (fun i => hK _) ?_
  obtain ⟨y, hy⟩ := hm
  exact ⟨y, fun i => hy _⟩

/-! ### The test map on a complex -/

/-- A point of `Π_r^{dd}(K)` has all its entries in `|K|`. -/
theorem mem_space_of_mem_PiK {N : ℕ} {K : Cx N} {dd : Fin r → ℕ} {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ PiK K dd) (i : Fin r) : x i ∈ K.space :=
  ⟨(hx.1.1 i).1, (hx.1.1 i).2, hx.2 i⟩

/-- The test map is continuous on `Π_r^{dd}(K)` if `f` is continuous on `|K|`. -/
theorem continuousOn_testPi_PiK {N : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space) :
    ContinuousOn (testPi f) (PiK K dd) :=
  continuous_pr.comp_continuousOn (continuousOn_pi.2 fun i =>
    hf.comp (continuous_apply i).continuousOn fun _ hx => mem_space_of_mem_PiK hx i)

/-- A zero of the test map on `Π_r^{dd}(K)` gives `r` pairwise disjoint faces of `K` of
dimensions `≤ dᵢ` whose images meet: the supports of the `xᵢ`, reindexed along the permutation
that witnesses the fitting. -/
theorem exists_disjFaces_of_testPi_eq_zero_PiK {N : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ PiK K dd)
    (h0 : testPi f x = 0) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ ∧ (∀ i, σ i ∈ K.faces) ∧
      ImagesMeet f σ := by
  obtain ⟨⟨hS, hdisj, π, hπ⟩, hK⟩ := hx
  have heq := testPi_eq_zero_iff.1 h0
  refine ⟨fun j => supp (x (π.symm j)), ⟨fun j => ⟨supp_nonempty_of_mem_Simplex (hS _), ?_⟩,
    fun i j hij => hdisj _ _ (π.symm.injective.ne hij)⟩, fun j => hK _, ?_⟩
  · have := hπ (π.symm j)
    rw [Equiv.apply_symm_apply] at this
    exact this
  · rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => hr.elim i⟩
    · exact ⟨f (x i₀), fun j => ⟨x (π.symm j), mem_face_supp (hS _), heq _ _⟩⟩

/-- If `f` has no `r`-fold coincidences on `K`, the test map is an `𝔖_r`-map
`Π_r^{dd}(K) → W_r^{⊕d} ∖ 0`. -/
theorem isSrMap_testPi_PiK {N : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space)
    (hno : NoCoincidence K dd f) :
    IsSrMap tupAct tupAct (PiK K dd) (Wne r d) (testPi f) :=
  ⟨continuousOn_testPi_PiK hf,
    fun x hx => ⟨testPi_mem_W f x, fun h0 => by
      obtain ⟨σ, hσ, hK, hm⟩ := exists_disjFaces_of_testPi_eq_zero_PiK hx h0
      exact hno σ hσ hK hm⟩,
    fun π x _ => testPi_tupAct f π x⟩

end TopComb

end
