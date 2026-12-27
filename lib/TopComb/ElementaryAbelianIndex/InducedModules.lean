module

public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Representations induced from proper subgroups

Let `G` be a group, `k` a commutative ring and `M` a representation of `G` over `k`.

* `TopComb.IsProperlyInduced ρ`: `M` is a finite direct sum of submodules `N i` that are permuted by
  `G` in such a way that no summand is fixed by all of `G`, `g (N i) ⊆ N (g i)`. For a finite group
  these are the finite direct sums of representations induced from proper subgroups
  (`TopComb.isProperlyInduced_iff_exists_ind`, in
  `TopComb.ElementaryAbelianIndex.InducedCriterion`).
* `TopComb.HasInducedFiltration ρ r`: `M` has a filtration `0 = M₀ ⊆ M₁ ⊆ ⋯ ⊆ M_r = M` by
  subrepresentations whose quotients `M_{i + 1} / M_i` are of this form;
  `TopComb.IsFilteredInduced ρ`: there is such a filtration of some length.

These are the classes `𝔍_G` and `𝔉𝔍_G` of the reference, there for `k = 𝔽_p`. The second class is
closed under extensions (`TopComb.HasInducedFiltration.extension`). A decomposition into permuted
summands is the input in applications (`TopComb.IsProperlyInduced.of_isInternal`).

Reference: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), Section 4.
-/

@[expose] public section

namespace TopComb

universe u v w

variable {k : Type v} [CommRing k] {G : Type w} [Group G]

section Defs

variable {M : Type u} [AddCommGroup M] [Module k M] (ρ : Representation k G M)

/-- A representation that is a finite internal direct sum of submodules `N i` which are permuted by
`G`, `g (N i) ⊆ N (g i)`, such that no summand is fixed by the whole group. -/
def IsProperlyInduced : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (_ : MulAction G ι) (N : ι → Submodule k M),
    (∀ i : ι, ∃ g : G, g • i ≠ i) ∧ iSupIndep N ∧ iSup N = ⊤ ∧ ∀ g i, (N i).map (ρ g) ≤ N (g • i)

variable {ρ}

/-- An internal direct sum of submodules that are permuted by `G` without a fixed summand. -/
theorem IsProperlyInduced.of_isInternal {ι : Type} [Finite ι] [DecidableEq ι] [MulAction G ι]
    {N : ι → Submodule k M} (h : DirectSum.IsInternal N) (hN : ∀ g i, (N i).map (ρ g) = N (g • i))
    (hf : ∀ i : ι, ∃ g : G, g • i ≠ i) : IsProperlyInduced ρ :=
  ⟨ι, inferInstance, inferInstance, N, hf, h.submodule_iSupIndep, h.submodule_iSup_eq_top,
    fun g i ↦ (hN g i).le⟩

/-- The projections onto the summands of a direct sum decomposition permuted by the group. -/
structure PermutedProjections (ρ : Representation k G M) (ι : Type) [Fintype ι]
    [MulAction G ι] where
  /-- The projection onto the summand with index `i`. -/
  proj : ι → M →ₗ[k] M
  sum_proj : ∀ m, ∑ i, proj i m = m
  proj_proj : ∀ i m, proj i (proj i m) = proj i m
  proj_proj_of_ne : ∀ i j m, i ≠ j → proj i (proj j m) = 0
  proj_smul : ∀ g i m, proj (g • i) (ρ g m) = ρ g (proj i m)

/-- A representation with projections onto permuted summands, none of them fixed, belongs to the
class. -/
theorem PermutedProjections.isProperlyInduced {ι : Type} [Fintype ι] [MulAction G ι]
    (P : PermutedProjections ρ ι) (hf : ∀ i : ι, ∃ g : G, g • i ≠ i) : IsProperlyInduced ρ := by
  refine ⟨ι, inferInstance, inferInstance, fun i ↦ (P.proj i).range, hf, ?_, ?_, ?_⟩
  · refine iSupIndep_def.2 fun i ↦ Submodule.disjoint_def.2 fun m hm hm' ↦ ?_
    obtain ⟨m, rfl⟩ := hm
    have h : (⨆ j, ⨆ (_ : j ≠ i), (P.proj j).range) ≤ (P.proj i).ker := by
      refine iSup₂_le fun j hj ↦ ?_
      rintro _ ⟨x, rfl⟩
      exact P.proj_proj_of_ne i j x hj.symm
    exact (P.proj_proj i m).symm.trans (h hm')
  · refine eq_top_iff.2 fun m _ ↦ ?_
    rw [← P.sum_proj m]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem (p := fun i ↦ (P.proj i).range) i ⟨m, rfl⟩
  · rintro g i _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨ρ g m, P.proj_smul g i m⟩

/-- The projections onto the summands of a representation in the class. -/
theorem IsProperlyInduced.exists_projections (h : IsProperlyInduced ρ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : MulAction G ι) (_ : PermutedProjections ρ ι),
      ∀ i : ι, ∃ g : G, g • i ≠ i := by
  classical
  obtain ⟨ι, _, _, N, hf, h₁, h₂, h₃⟩ := h
  have := Fintype.ofFinite ι
  have hN : DirectSum.IsInternal N :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h₁ h₂
  let e : DirectSum ι (fun i ↦ N i) ≃ₗ[k] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hN
  let pr (i : ι) : M →ₗ[k] M :=
    (N i).subtype ∘ₗ DirectSum.component k ι (fun i ↦ N i) i ∘ₗ e.symm.toLinearMap
  have hmem (i : ι) (m : M) : pr i m ∈ N i := Subtype.prop _
  have hsame (i j : ι) (m : M) (hm : m ∈ N j) : pr i m = if i = j then m else 0 := by
    have h : e.symm m = DirectSum.lof k ι (fun i ↦ N i) j ⟨m, hm⟩ :=
      e.symm_apply_eq.2 (DirectSum.coeLinearMap_lof N j ⟨m, hm⟩).symm
    change ((DirectSum.component k ι (fun i ↦ N i) i (e.symm m) : N i) : M) = _
    rw [h]
    split_ifs with hij
    · subst hij
      rw [DirectSum.component.lof_self]
    · exact congrArg Subtype.val (DirectSum.of_eq_of_ne (β := fun i ↦ N i) j i ⟨m, hm⟩ hij)
  have hsum (m : M) : ∑ i, pr i m = m := by
    refine Eq.trans ?_ ((congrArg e (DirectSum.sum_univ_of (e.symm m))).trans
      (e.apply_symm_apply m))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (DirectSum.coeLinearMap_lof N i _).symm
  refine ⟨ι, inferInstance, inferInstance, ⟨pr, hsum, fun i m ↦ ?_, fun i j m hij ↦ ?_,
    fun g i m ↦ ?_⟩, hf⟩
  · rw [hsame i i _ (hmem i m), ite_eq_left rfl]
  · rw [hsame i j _ (hmem j m), ite_eq_right hij]
  · conv_lhs => rw [← hsum m, map_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [hsame _ _ _ (h₃ g i ⟨_, hmem i m, rfl⟩), ite_eq_left rfl]
    · intro j _ hj
      rw [hsame _ _ _ (h₃ g j ⟨_, hmem j m, rfl⟩),
        ite_eq_right fun h ↦ hj (MulAction.injective g h).symm]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim

theorem isProperlyInduced_iff_exists_projections : IsProperlyInduced ρ ↔
    ∃ (ι : Type) (_ : Fintype ι) (_ : MulAction G ι) (_ : PermutedProjections ρ ι),
      ∀ i : ι, ∃ g : G, g • i ≠ i :=
  ⟨IsProperlyInduced.exists_projections, fun ⟨_, _, _, P, hf⟩ ↦ P.isProperlyInduced hf⟩

/-- The zero representation belongs to the class. -/
theorem isProperlyInduced_of_subsingleton [Subsingleton M] : IsProperlyInduced ρ :=
  ⟨Empty, inferInstance,
    { smul _ i := i, one_smul i := i.elim, mul_smul _ _ i := i.elim }, Empty.elim,
    fun i ↦ i.elim, fun i ↦ i.elim, Subsingleton.elim _ _, fun _ i ↦ i.elim⟩

/-- The projections for an isomorphic representation. -/
def PermutedProjections.congr {ι : Type} [Fintype ι] [MulAction G ι] (P : PermutedProjections ρ ι)
    {M' : Type*} [AddCommGroup M'] [Module k M'] {σ : Representation k G M'} (e : M ≃ₗ[k] M')
    (he : ∀ g m, e (ρ g m) = σ g (e m)) : PermutedProjections σ ι where
  proj i := e.toLinearMap ∘ₗ P.proj i ∘ₗ e.symm.toLinearMap
  sum_proj m := by
    change ∑ i, e (P.proj i (e.symm m)) = m
    rw [← map_sum, P.sum_proj, e.apply_symm_apply]
  proj_proj i m := by
    change e (P.proj i (e.symm (e (P.proj i (e.symm m))))) = _
    rw [e.symm_apply_apply, P.proj_proj]
    rfl
  proj_proj_of_ne i j m h := by
    change e (P.proj i (e.symm (e (P.proj j (e.symm m))))) = _
    rw [e.symm_apply_apply, P.proj_proj_of_ne i j _ h, map_zero]
  proj_smul g i m := by
    change e (P.proj (g • i) (e.symm (σ g m))) = σ g (e (P.proj i (e.symm m)))
    have h : e.symm (σ g m) = ρ g (e.symm m) := by
      rw [e.symm_apply_eq, he, e.apply_symm_apply]
    rw [h, P.proj_smul, he]

/-- The class is closed under isomorphisms. -/
theorem IsProperlyInduced.congr (h : IsProperlyInduced ρ) {M' : Type*} [AddCommGroup M']
    [Module k M'] {σ : Representation k G M'} (e : M ≃ₗ[k] M')
    (he : ∀ g m, e (ρ g m) = σ g (e m)) : IsProperlyInduced σ := by
  obtain ⟨ι, _, _, P, hf⟩ := h.exists_projections
  exact (P.congr e he).isProperlyInduced hf

/-- The class is closed under finite direct sums. -/
theorem IsProperlyInduced.directSum {J : Type} [Finite J] [DecidableEq J] {A : J → Type*}
    [∀ j, AddCommGroup (A j)] [∀ j, Module k (A j)] {σ : ∀ j, Representation k G (A j)}
    (h : ∀ j, IsProperlyInduced (σ j)) : IsProperlyInduced (Representation.directSum σ) := by
  have := Fintype.ofFinite J
  choose ι hι hι' P hf using fun j ↦ (h j).exists_projections
  let act : MulAction G (Σ j, ι j) :=
    { smul g x := ⟨x.1, g • x.2⟩
      one_smul x := Sigma.ext rfl (heq_of_eq (one_smul G x.2))
      mul_smul g g' x := Sigma.ext rfl (heq_of_eq (mul_smul g g' x.2)) }
  let pr (x : Σ j, ι j) : DirectSum J A →ₗ[k] DirectSum J A :=
    DirectSum.lof k J A x.1 ∘ₗ (P x.1).proj x.2 ∘ₗ DirectSum.component k J A x.1
  have hpr (x : Σ j, ι j) (m : DirectSum J A) :
      pr x m = DirectSum.lof k J A x.1 ((P x.1).proj x.2 (m x.1)) := rfl
  refine PermutedProjections.isProperlyInduced (ι := Σ j, ι j) ⟨pr, fun m ↦ ?_, fun x m ↦ ?_,
    fun x y m hxy ↦ ?_, fun g x m ↦ ?_⟩ ?_
  · rw [Fintype.sum_sigma]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (DirectSum.sum_univ_of (β := A) m)
    simp only [hpr]
    exact (map_sum (DirectSum.lof k J A j) _ _).symm.trans (congrArg _ ((P j).sum_proj (m j)))
  · rw [hpr, hpr, DirectSum.lof_apply, (P x.1).proj_proj]
  · obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    rw [hpr, hpr]
    by_cases hij : i = j
    · subst hij
      dsimp only
      rw [DirectSum.lof_apply, (P i).proj_proj_of_ne _ _ _ fun h ↦ hxy (congrArg (Sigma.mk i) h),
        map_zero]
    · have h : (DirectSum.lof k J A j ((P j).proj y (m j))) i = 0 :=
        DirectSum.of_eq_of_ne j i _ hij
      dsimp only
      rw [h, map_zero, map_zero]
  · change DirectSum.lof k J A x.1 ((P x.1).proj (g • x.2) ((DirectSum.lmap fun j ↦ σ j g) m x.1)) =
      (DirectSum.lmap fun j ↦ σ j g) (DirectSum.lof k J A x.1 ((P x.1).proj x.2 (m x.1)))
    rw [DirectSum.lmap_lof, DirectSum.lmap_apply, (P x.1).proj_smul]
  · rintro ⟨j, i⟩
    obtain ⟨g, hg⟩ := hf j i
    exact ⟨g, fun h ↦ hg (eq_of_heq (Sigma.ext_iff.1 h).2)⟩

/-- The class does not change under an isomorphism of groups. -/
theorem IsProperlyInduced.of_comp {H : Type*} [Group H] (φ : G ≃* H) {τ : Representation k H M}
    (h : IsProperlyInduced (τ.comp φ.toMonoidHom)) : IsProperlyInduced τ := by
  obtain ⟨ι, _, _, P, hf⟩ := h.exists_projections
  let act : MulAction H ι := MulAction.compHom ι φ.symm.toMonoidHom
  have hact (g : G) (i : ι) : φ g • i = g • i := congrArg (· • i) (φ.symm_apply_apply g)
  refine PermutedProjections.isProperlyInduced (ι := ι) ⟨P.proj, P.sum_proj, P.proj_proj,
    P.proj_proj_of_ne, fun h i m ↦ ?_⟩ fun i ↦ ?_
  · obtain ⟨g, rfl⟩ := φ.surjective h
    rw [hact]
    exact P.proj_smul g i m
  · obtain ⟨g, hg⟩ := hf i
    exact ⟨φ g, by rwa [hact]⟩

end Defs

/-! ### Filtrations -/

section Filtration

variable {M : Type u} [AddCommGroup M] [Module k M] {ρ : Representation k G M}

/-- The representation on the quotient `B / (A ∩ B)` of two subrepresentations. -/
def layerRepresentation (A B : Subrepresentation ρ) :
    Representation k G (B.toSubmodule ⧸ A.toSubmodule.comap B.toSubmodule.subtype) :=
  B.toRepresentation.quotient _ fun g _ hx ↦ A.apply_mem_toSubmodule g hx

variable (ρ) in
/-- A filtration `0 = M₀ ⊆ M₁ ⊆ ⋯ ⊆ M_r = M` of length `r` by subrepresentations such that all
quotients `M_{i + 1} / M_i` are direct sums of representations induced from proper subgroups. -/
def HasInducedFiltration (r : ℕ) : Prop :=
  ∃ F : ℕ → Subrepresentation ρ, F 0 = ⊥ ∧ F r = ⊤ ∧
    ∀ i < r, F i ≤ F (i + 1) ∧ IsProperlyInduced (layerRepresentation (F i) (F (i + 1)))

variable (ρ) in
/-- A representation with a finite filtration whose quotients are direct sums of representations
induced from proper subgroups. -/
def IsFilteredInduced : Prop :=
  ∃ r, HasInducedFiltration ρ r

/-- The quotient `B / (A ∩ B)` belongs to the class if `B` has an equivariant surjection with kernel
`A ∩ B` onto a representation of the class. -/
theorem isProperlyInduced_layer {A B : Subrepresentation ρ} {Q : Type*} [AddCommGroup Q]
    [Module k Q] {τ : Representation k G Q} (hτ : IsProperlyInduced τ)
    (φ : B.toSubmodule →ₗ[k] Q) (hφ : ∀ g x, φ (B.toRepresentation g x) = τ g (φ x))
    (hs : Function.Surjective φ) (hk : ∀ x, φ x = 0 ↔ x.1 ∈ A) :
    IsProperlyInduced (layerRepresentation A B) := by
  have h : A.toSubmodule.comap B.toSubmodule.subtype = φ.ker := Submodule.ext fun x ↦ (hk x).symm
  let e := Submodule.quotEquivOfEq _ _ h ≪≫ₗ φ.quotKerEquivOfSurjective hs
  have he (x : B.toSubmodule) : e (Submodule.Quotient.mk x) = φ x := rfl
  refine hτ.congr e.symm fun g q ↦ ?_
  obtain ⟨x, rfl⟩ := hs q
  rw [e.symm_apply_eq, ← hφ, ← he x, e.symm_apply_apply]
  rfl

/-- An equivariant surjection onto the representation `B / (A ∩ B)` of the class. -/
theorem IsProperlyInduced.congr_layer {A B : Subrepresentation ρ}
    (h : IsProperlyInduced (layerRepresentation A B)) {Q : Type*} [AddCommGroup Q]
    [Module k Q] {τ : Representation k G Q}
    (φ : B.toSubmodule →ₗ[k] Q) (hφ : ∀ g x, φ (B.toRepresentation g x) = τ g (φ x))
    (hs : Function.Surjective φ) (hk : ∀ x, φ x = 0 ↔ x.1 ∈ A) : IsProperlyInduced τ := by
  have hk' : A.toSubmodule.comap B.toSubmodule.subtype = φ.ker := Submodule.ext fun x ↦ (hk x).symm
  refine h.congr (Submodule.quotEquivOfEq _ _ hk' ≪≫ₗ φ.quotKerEquivOfSurjective hs) fun g q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact hφ g x

/-- A filtration of length zero exists only on the zero representation. -/
theorem hasInducedFiltration_zero_iff : HasInducedFiltration ρ 0 ↔ Subsingleton M := by
  constructor
  · rintro ⟨F, h₀, h₁, -⟩
    refine ⟨fun x y ↦ ?_⟩
    have h (z : M) : z = 0 := by
      have hz : z ∈ (⊤ : Subrepresentation ρ).toSubmodule := trivial
      rw [← h₁, h₀] at hz
      exact hz
    rw [h x, h y]
  · intro _
    exact ⟨fun _ ↦ ⊥, rfl, Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _),
      fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩

/-- **The last step of a filtration**: a filtration of length `r + 1` consists of a filtration of
length `r` of a subrepresentation with a quotient that is a direct sum of representations induced
from proper subgroups. -/
theorem hasInducedFiltration_succ_iff {r : ℕ} : HasInducedFiltration ρ (r + 1) ↔
    ∃ N : Subrepresentation ρ, HasInducedFiltration N.toRepresentation r ∧
      IsProperlyInduced N.quotient := by
  constructor
  · rintro ⟨F, h₀, h₁, hF⟩
    have hle (i : ℕ) (hi : i ≤ r) : F i ≤ F r := by
      have h (j : ℕ) (hij : i ≤ j) : j ≤ r → F i ≤ F j := by
        induction j, hij using Nat.le_induction with
        | base => exact fun _ ↦ le_rfl
        | succ j _ ih => exact fun hj ↦ (ih (by omega)).trans (hF j (by omega)).1
      exact h r hi le_rfl
    refine ⟨F r, ⟨fun i ↦ ⟨(F i).toSubmodule.comap (F r).toSubmodule.subtype, fun g x hx ↦
      (F i).apply_mem_toSubmodule g hx⟩, ?_, ?_,
        fun i hi ↦ ⟨fun x hx ↦ (hF i (by omega)).1 hx, ?_⟩⟩, ?_⟩
    · refine Subrepresentation.toSubmodule_injective (Submodule.ext fun x ↦ ?_)
      change x.1 ∈ (F 0).toSubmodule ↔ x = 0
      rw [h₀]
      exact Submodule.coe_eq_zero
    · refine Subrepresentation.toSubmodule_injective (Submodule.ext fun x ↦ ?_)
      exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
    · let φ : ((F (i + 1)).toSubmodule.comap (F r).toSubmodule.subtype) →ₗ[k]
          (F (i + 1)).toSubmodule :=
        ((F r).toSubmodule.subtype ∘ₗ Submodule.subtype _).codRestrict _ fun x ↦ x.2
      refine isProperlyInduced_layer (hF i (by omega)).2 (Submodule.mkQ _ ∘ₗ φ) (fun _ _ ↦ rfl)
        ((Submodule.mkQ_surjective _).comp fun x ↦
          ⟨⟨⟨x.1, hle (i + 1) hi x.2⟩, x.2⟩, rfl⟩) fun x ↦ ?_
      exact Submodule.Quotient.mk_eq_zero _
    · have h := (hF r (by omega)).2
      have h₁' (x : M) : x ∈ (F (r + 1)).toSubmodule := by
        rw [h₁]
        trivial
      exact h.congr_layer (Submodule.mkQ _ ∘ₗ (F (r + 1)).toSubmodule.subtype) (fun _ _ ↦ rfl)
        ((Submodule.mkQ_surjective _).comp fun x ↦ ⟨⟨x, h₁' x⟩, rfl⟩)
        fun x ↦ Submodule.Quotient.mk_eq_zero _
  · rintro ⟨N, ⟨F, h₀, h₁, hF⟩, hN⟩
    let F' (i : ℕ) : Subrepresentation ρ := if i ≤ r then
      ⟨(F i).toSubmodule.map N.toSubmodule.subtype, fun g x hx ↦ by
        obtain ⟨x, hx, rfl⟩ := hx
        exact ⟨_, (F i).apply_mem_toSubmodule g hx, rfl⟩⟩ else ⊤
    have hF' (i : ℕ) (hi : i ≤ r) (x : N.toSubmodule) : x.1 ∈ (F' i).toSubmodule ↔ x ∈ F i := by
      have h : (F' i).toSubmodule = (F i).toSubmodule.map N.toSubmodule.subtype := by
        simp only [F', ite_eq_left hi]
      rw [h]
      exact ⟨fun ⟨y, hy, hy'⟩ ↦ (Subtype.ext hy' : y = x) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hF'' (i : ℕ) (hi : i ≤ r) (x : M) (hx : x ∈ (F' i).toSubmodule) : x ∈ N.toSubmodule := by
      simp only [F', ite_eq_left hi] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    have htop : (F' (r + 1)).toSubmodule = ⊤ := by
      simp only [F', ite_eq_right (Nat.not_succ_le_self r)]
      rfl
    have hr (x : M) : x ∈ (F' r).toSubmodule ↔ x ∈ N.toSubmodule :=
      ⟨hF'' r le_rfl x, fun hx ↦ (hF' r le_rfl ⟨x, hx⟩).2 (by rw [h₁]; trivial)⟩
    refine ⟨F', ?_, Subrepresentation.toSubmodule_injective htop, fun i hi ↦ ?_⟩
    · refine Subrepresentation.toSubmodule_injective (Submodule.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩)
      · have h := (hF' 0 r.zero_le ⟨x, hF'' 0 r.zero_le x hx⟩).1 hx
        rw [h₀] at h
        exact congrArg Subtype.val (show (⟨x, _⟩ : N.toSubmodule) = 0 from h)
      · intro hx
        rw [show x = 0 from hx]
        exact Submodule.zero_mem _
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · refine ⟨fun x hx ↦ (hF' (i + 1) hi ⟨x, hF'' i hi.le x hx⟩).2
          ((hF i hi).1 ((hF' i hi.le ⟨x, _⟩).1 hx)), ?_⟩
        let ψ : (F' (i + 1)).toSubmodule →ₗ[k] N.toSubmodule :=
          (F' (i + 1)).toSubmodule.subtype.codRestrict _ fun x ↦ hF'' (i + 1) hi _ x.2
        let φ : (F' (i + 1)).toSubmodule →ₗ[k] (F (i + 1)).toSubmodule :=
          ψ.codRestrict _ fun x ↦ (hF' (i + 1) hi (ψ x)).1 x.2
        refine isProperlyInduced_layer (hF i hi).2 (Submodule.mkQ _ ∘ₗ φ) (fun _ _ ↦ rfl)
          ((Submodule.mkQ_surjective _).comp fun x ↦
            ⟨⟨x.1.1, (hF' (i + 1) hi x.1).2 x.2⟩, rfl⟩) fun x ↦ ?_
        exact (Submodule.Quotient.mk_eq_zero _).trans (hF' i hi.le (ψ x)).symm
      · refine ⟨fun x _ ↦ (htop ▸ trivial : x ∈ (F' (i + 1)).toSubmodule), ?_⟩
        refine isProperlyInduced_layer hN
          (Submodule.mkQ _ ∘ₗ (F' (i + 1)).toSubmodule.subtype) (fun _ _ ↦ rfl)
          ((Submodule.mkQ_surjective _).comp fun x ↦ ⟨⟨x, htop ▸ trivial⟩, rfl⟩) fun x ↦ ?_
        exact (Submodule.Quotient.mk_eq_zero _).trans (hr x.1).symm

/-- Filtrations of isomorphic representations. -/
theorem HasInducedFiltration.congr {r : ℕ} (h : HasInducedFiltration ρ r) {M' : Type*}
    [AddCommGroup M'] [Module k M'] {σ : Representation k G M'} (e : M ≃ₗ[k] M')
    (he : ∀ g m, e (ρ g m) = σ g (e m)) : HasInducedFiltration σ r := by
  obtain ⟨F, h₀, h₁, hF⟩ := h
  have he' (g : G) (m : M') : e.symm (σ g m) = ρ g (e.symm m) := by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  refine ⟨fun i ↦ ⟨(F i).toSubmodule.comap e.symm.toLinearMap, fun g x hx ↦ ?_⟩, ?_, ?_,
    fun i hi ↦ ⟨fun x hx ↦ (hF i hi).1 hx, ?_⟩⟩
  · refine (congrArg (· ∈ (F i).toSubmodule) (he' g x)).mpr ?_
    exact (F i).apply_mem_toSubmodule g hx
  · refine Subrepresentation.toSubmodule_injective (Submodule.ext fun x ↦ ?_)
    change e.symm x ∈ (F 0).toSubmodule ↔ x = 0
    rw [h₀]
    exact e.symm.map_eq_zero_iff
  · refine Subrepresentation.toSubmodule_injective (Submodule.ext fun x ↦ ?_)
    change e.symm x ∈ (F r).toSubmodule ↔ _
    rw [h₁]
    exact Iff.rfl
  · let φ : ((F (i + 1)).toSubmodule.comap e.symm.toLinearMap) →ₗ[k] (F (i + 1)).toSubmodule :=
      (e.symm.toLinearMap ∘ₗ Submodule.subtype _).codRestrict _ fun x ↦ x.2
    refine isProperlyInduced_layer (hF i hi).2 (Submodule.mkQ _ ∘ₗ φ) (fun g x ↦ ?_)
      ((Submodule.mkQ_surjective _).comp fun x ↦ ⟨⟨e x.1, ?_⟩, Subtype.ext (e.symm_apply_apply _)⟩)
        fun x ↦ Submodule.Quotient.mk_eq_zero _
    · exact congrArg (Submodule.mkQ _) (Subtype.ext (he' g x.1))
    · change e.symm (e x.1) ∈ (F (i + 1)).toSubmodule
      rw [e.symm_apply_apply]
      exact x.2

/-- A direct sum of representations induced from proper subgroups has a filtration of length
one. -/
theorem IsProperlyInduced.hasInducedFiltration (h : IsProperlyInduced ρ) :
    HasInducedFiltration ρ 1 := by
  refine hasInducedFiltration_succ_iff.2 ⟨⊥, hasInducedFiltration_zero_iff.2
    (inferInstanceAs (Subsingleton (⊥ : Submodule k M))), ?_⟩
  exact h.congr (Submodule.quotEquivOfEqBot _ rfl).symm fun _ _ ↦ rfl

theorem IsProperlyInduced.isFilteredInduced (h : IsProperlyInduced ρ) : IsFilteredInduced ρ :=
  ⟨1, h.hasInducedFiltration⟩

/-- The zero representation has a filtration. -/
theorem isFilteredInduced_of_subsingleton [Subsingleton M] : IsFilteredInduced ρ :=
  ⟨0, hasInducedFiltration_zero_iff.2 inferInstance⟩

/-- **Extensions**: for an exact sequence `0 → L → M → N → 0` of representations, filtrations of
length `r` of `L` and of length `s` of `N` give a filtration of length `r + s` of `M`. -/
theorem HasInducedFiltration.extension {L : Type*} [AddCommGroup L] [Module k L]
    {σ : Representation k G L} {r s : ℕ} (hσ : HasInducedFiltration σ r) :
    ∀ {M : Type u} [AddCommGroup M] [Module k M] {ρ : Representation k G M} {N : Type u}
      [AddCommGroup N] [Module k N] {τ : Representation k G N}, HasInducedFiltration τ s →
      ∀ (i : L →ₗ[k] M) (p : M →ₗ[k] N), (∀ g x, i (σ g x) = ρ g (i x)) →
        (∀ g x, p (ρ g x) = τ g (p x)) → Function.Injective i → Function.Surjective p →
          (∀ x, p x = 0 ↔ x ∈ i.range) → HasInducedFiltration ρ (r + s) := by
  induction s with
  | zero =>
    intro M _ _ ρ N _ _ τ hτ i p hi _ hinj _ hex
    have := hasInducedFiltration_zero_iff.1 hτ
    refine hσ.congr (LinearEquiv.ofBijective i ⟨hinj, fun x ↦ ?_⟩) hi
    exact (hex x).1 (Subsingleton.elim _ _)
  | succ s ih =>
    intro M _ _ ρ N _ _ τ hτ i p hi hp hinj hsurj hex
    obtain ⟨N', hN', hQ⟩ := hasInducedFiltration_succ_iff.1 hτ
    let M' : Subrepresentation ρ := ⟨N'.toSubmodule.comap p, fun g x hx ↦ by
      refine (congrArg (· ∈ N'.toSubmodule) (hp g x)).mpr ?_
      exact N'.apply_mem_toSubmodule g hx⟩
    have hiM (x : L) : i x ∈ M'.toSubmodule := by
      change p (i x) ∈ N'.toSubmodule
      rw [(hex _).2 ⟨x, rfl⟩]
      exact Submodule.zero_mem _
    refine hasInducedFiltration_succ_iff.2 ⟨M', ?_, ?_⟩
    · refine ih hN' (i.codRestrict _ hiM) (p.restrict (q := N'.toSubmodule) fun x hx ↦ hx)
        (fun g x ↦ Subtype.ext (hi g x)) (fun g x ↦ Subtype.ext (hp g x.1))
        (fun x y h ↦ hinj (congrArg Subtype.val h)) (fun y ↦ ?_) fun x ↦ ?_
      · obtain ⟨x, hx⟩ := hsurj y.1
        exact ⟨⟨x, show p x ∈ _ from hx ▸ y.2⟩, Subtype.ext hx⟩
      · refine (Subtype.ext_iff.trans (hex x.1)).trans ⟨fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩,
          fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩⟩
    · let φ : M →ₗ[k] N ⧸ N'.toSubmodule := N'.toSubmodule.mkQ ∘ₗ p
      have hφ : Function.Surjective φ := (Submodule.mkQ_surjective _).comp hsurj
      have hker : φ.ker = M'.toSubmodule := by
        rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      let e : (M ⧸ M'.toSubmodule) ≃ₗ[k] (N ⧸ N'.toSubmodule) :=
        Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ φ.quotKerEquivOfSurjective hφ
      refine hQ.congr e.symm fun g q ↦ ?_
      obtain ⟨x, rfl⟩ := hφ q
      have h₁ : N'.quotient g (φ x) = e (Submodule.Quotient.mk (ρ g x)) :=
        congrArg (Submodule.mkQ _) (hp g x).symm
      have h₂ : φ x = e (Submodule.Quotient.mk x) := rfl
      rw [h₁, h₂, e.symm_apply_apply, e.symm_apply_apply]
      rfl

/-- **Extensions**: for an exact sequence `0 → L → M → N → 0` of representations with `L` and `N` in
the class, `M` belongs to the class. -/
theorem IsFilteredInduced.extension {L : Type*} [AddCommGroup L] [Module k L]
    {σ : Representation k G L} (hσ : IsFilteredInduced σ) {N : Type u} [AddCommGroup N] [Module k N]
    {τ : Representation k G N} (hτ : IsFilteredInduced τ) (i : L →ₗ[k] M) (p : M →ₗ[k] N)
    (hi : ∀ g x, i (σ g x) = ρ g (i x)) (hp : ∀ g x, p (ρ g x) = τ g (p x))
    (hinj : Function.Injective i) (hsurj : Function.Surjective p)
    (hex : ∀ x, p x = 0 ↔ x ∈ i.range) : IsFilteredInduced ρ := by
  obtain ⟨r, hr⟩ := hσ
  obtain ⟨s, hs⟩ := hτ
  exact ⟨r + s, hr.extension hs i p hi hp hinj hsurj hex⟩

/-- The class is closed under isomorphisms. -/
theorem IsFilteredInduced.congr (h : IsFilteredInduced ρ) {M' : Type*} [AddCommGroup M']
    [Module k M'] {σ : Representation k G M'} (e : M ≃ₗ[k] M')
    (he : ∀ g m, e (ρ g m) = σ g (e m)) : IsFilteredInduced σ :=
  h.imp fun _ hr ↦ hr.congr e he

/-- Filtrations do not change under an isomorphism of groups. -/
theorem HasInducedFiltration.of_comp {H : Type*} [Group H] (φ : G ≃* H)
    {τ : Representation k H M} {r : ℕ} (h : HasInducedFiltration (τ.comp φ.toMonoidHom) r) :
    HasInducedFiltration τ r := by
  obtain ⟨F, h₀, h₁, hF⟩ := h
  refine ⟨fun i ↦ ⟨(F i).toSubmodule, fun g x hx ↦ ?_⟩, ?_, ?_, fun i hi ↦ ⟨(hF i hi).1, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := φ.surjective g
    exact (F i).apply_mem_toSubmodule g hx
  · have h : (F 0).toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule h₀
    exact Subrepresentation.toSubmodule_injective h
  · have h : (F r).toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule h₁
    exact Subrepresentation.toSubmodule_injective h
  · exact IsProperlyInduced.of_comp φ (hF i hi).2

theorem IsFilteredInduced.of_comp {H : Type*} [Group H] (φ : G ≃* H) {τ : Representation k H M}
    (h : IsFilteredInduced (τ.comp φ.toMonoidHom)) : IsFilteredInduced τ :=
  h.imp fun _ hr ↦ hr.of_comp φ

end Filtration

end TopComb
