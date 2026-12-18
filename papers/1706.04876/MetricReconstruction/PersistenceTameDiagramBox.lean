module

public import MetricReconstruction.PersistenceTameDiagram

@[expose] public section

/-!
# The box inequality for q-tame persistence modules

An interleaving transports the classes of a rectangle into the classes
of the expanded rectangle. The proof compares finite-dimensional subquotients
of images intersected with kernels.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal

namespace MetricReconstruction

variable {k : Type*} [Field k]

private theorem finrank_inf_ker_add_finrank_map
    {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : M →ₗ[k] N) (P : Submodule k M) [Module.Finite k P] :
    Module.finrank k (P ⊓ g.ker : Submodule k M) + Module.finrank k (P.map g) =
      Module.finrank k P := by
  have h := (g.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, LinearMap.domRestrict, LinearMap.range_comp, P.range_subtype]
    at h
  have e := Submodule.equivMapOfInjective P.subtype P.subtype_injective
    (g.ker.comap P.subtype)
  have he := e.finrank_eq
  rw [Submodule.map_comap_subtype] at he
  omega

private theorem finrank_nested_subspace_le_of_map
    {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : M →ₗ[k] N) {A B X : Submodule k M} {C D : Submodule k N}
    [Module.Finite k B] [Module.Finite k D]
    (hAB : A ≤ B) (hXB : X ≤ B) (hCD : C ≤ D)
    (hmap : X.map g = D) (hsmall : (X ⊓ A).map g ≤ C) :
    Module.finrank k D + Module.finrank k A ≤ Module.finrank k B + Module.finrank k C := by
  have : Module.Finite k A :=
    Module.Finite.of_injective (Submodule.inclusion hAB) (Submodule.inclusion_injective hAB)
  have : Module.Finite k X :=
    Module.Finite.of_injective (Submodule.inclusion hXB) (Submodule.inclusion_injective hXB)
  let q := C.mkQ.comp g
  have hX := finrank_inf_ker_add_finrank_map q X
  have hD := finrank_inf_ker_add_finrank_map C.mkQ D
  have he : X.map q = D.map C.mkQ := by
    dsimp only [q]
    rw [Submodule.map_comp, hmap]
  rw [he] at hX
  rw [Submodule.ker_mkQ, inf_eq_right.mpr hCD] at hD
  have hXA : X ⊓ A ≤ X ⊓ q.ker := by
    refine le_inf inf_le_left fun x hx => LinearMap.mem_ker.mpr ?_
    change C.mkQ (g x) = 0
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact hsmall (Submodule.mem_map_of_mem hx)
  have hfin := Submodule.finrank_mono hXA
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq X A
  have htop := Submodule.finrank_mono (sup_le hXB hAB)
  omega

/-- The rectangle count is the difference of the dimensions of classes
that die across its death range and are seen at its two birth thresholds. -/
theorem persistenceRectangleCount_eq_finrank_sub {V : ℝ≥0 ⥤ ModuleCat k}
    (hV : IsQTamePersistenceModule V) {a b c d : ℝ≥0}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    persistenceRectangleCount V hab hbc hcd =
      Module.finrank k ((V.map (homOfLE hbc.le)).hom.range ⊓
        (V.map (homOfLE hcd)).hom.ker : Submodule k (V.obj c)) -
      Module.finrank k ((V.map (homOfLE (hab.trans hbc.le))).hom.range ⊓
        (V.map (homOfLE hcd)).hom.ker : Submodule k (V.obj c)) := by
  let A := (V.map (homOfLE (hab.trans hbc.le))).hom.range
  let B := (V.map (homOfLE hbc.le)).hom.range
  let g := (V.map (homOfLE hcd)).hom
  have : Module.Finite k A := hV (hab.trans_lt hbc)
  have : Module.Finite k B := hV hbc
  have hA := finrank_inf_ker_add_finrank_map g A
  have hB := finrank_inf_ker_add_finrank_map g B
  have hAmap : Module.finrank k (A.map g) =
      persistenceRank V ((hab.trans hbc.le).trans hcd) := by
    rw [persistenceRank, ← homOfLE_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.range_comp]
  have hBmap : Module.finrank k (B.map g) = persistenceRank V (hbc.le.trans hcd) := by
    rw [persistenceRank, ← homOfLE_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.range_comp]
  rw [hAmap] at hA
  rw [hBmap] at hB
  change _ = Module.finrank k (B ⊓ g.ker : Submodule k (V.obj c)) -
    Module.finrank k (A ⊓ g.ker : Submodule k (V.obj c))
  have hcount := persistenceRectangleCount_cast hV hab hbc hcd
  change Module.finrank k (A ⊓ g.ker : Submodule k (V.obj c)) + _ =
    persistenceRank V (hab.trans hbc.le) at hA
  change Module.finrank k (B ⊓ g.ker : Submodule k (V.obj c)) + _ =
    persistenceRank V hbc.le at hB
  omega

private theorem persistenceMap_apply_comp (V : ℝ≥0 ⥤ ModuleCat k) {a b c : ℝ≥0}
    (hab : a ≤ b) (hbc : b ≤ c) (x : V.obj a) :
    (V.map (homOfLE hbc)).hom ((V.map (homOfLE hab)).hom x) =
      (V.map (homOfLE (hab.trans hbc))).hom x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← V.map_comp]
  rfl

private theorem interleaving_φ_ψ_apply {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (zero_le : 0 ≤ δ)) (t : ℝ≥0) (x : V.obj t) :
    (I.ψ (t + δ)).hom ((I.φ t).hom x) =
      (V.map (homOfLE
        ((le_add_of_nonneg_right (zero_le : 0 ≤ δ) : t ≤ t + δ).trans
          (le_add_of_nonneg_right (zero_le : 0 ≤ δ))))).hom x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.φ_ψ t)) x

private theorem interleaving_naturality_ψ_apply {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (zero_le : 0 ≤ δ)) {s t : ℝ≥0} (h : s ≤ t) (x : W.obj s) :
    (I.ψ t).hom ((W.map (homOfLE h)).hom x) =
      (V.map (homOfLE (add_le_add_left h δ))).hom ((I.ψ s).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.naturality_ψ h)) x

private theorem interleaving_naturality_φ_apply {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (zero_le : 0 ≤ δ)) {s t : ℝ≥0} (h : s ≤ t) (x : V.obj s) :
    (I.φ t).hom ((V.map (homOfLE h)).hom x) =
      (W.map (homOfLE (add_le_add_left h δ))).hom ((I.φ s).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.naturality_φ h)) x

/-- The rectangle count of one member of an interleaving is bounded by the
count of the rectangle expanded by the interleaving size in the other member.
Both rectangles are assumed to be strictly separated from the diagonal. -/
theorem persistenceRectangleCount_le_of_interleaving
    {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (zero_le : 0 ≤ δ))
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    {a b c d : ℝ≥0} (hab : a + δ ≤ b) (hbc : b + δ < c) (hcd : c + δ ≤ d) :
    persistenceRectangleCount V hab (lt_of_le_of_lt (le_add_of_nonneg_right zero_le)
      (hbc.trans_le (le_add_of_nonneg_right zero_le))) hcd ≤
      persistenceRectangleCount W
        ((le_add_of_nonneg_right (zero_le : 0 ≤ δ)).trans
          (hab.trans (le_add_of_nonneg_right zero_le))) hbc
        ((le_add_of_nonneg_right (zero_le : 0 ≤ δ)).trans
          (hcd.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ)))) := by
  classical
  let ab : a ≤ b + δ := (le_add_of_nonneg_right zero_le).trans
    (hab.trans (le_add_of_nonneg_right zero_le))
  let cd : c ≤ d + δ := (le_add_of_nonneg_right zero_le).trans
    (hcd.trans (le_add_of_nonneg_right zero_le))
  let bc : b < c + δ :=
    (le_add_of_nonneg_right zero_le).trans_lt
      (hbc.trans_le (le_add_of_nonneg_right zero_le))
  let A₀ := (W.map (homOfLE (ab.trans hbc.le))).hom.range
  let B₀ := (W.map (homOfLE hbc.le)).hom.range
  let C₀ := (V.map (homOfLE (hab.trans bc.le))).hom.range
  let D₀ := (V.map (homOfLE bc.le)).hom.range
  let A := A₀ ⊓ (W.map (homOfLE cd)).hom.ker
  let B := B₀ ⊓ (W.map (homOfLE cd)).hom.ker
  let C := C₀ ⊓ (V.map (homOfLE hcd)).hom.ker
  let D := D₀ ⊓ (V.map (homOfLE hcd)).hom.ker
  let g := (I.ψ c).hom
  let X := B ⊓ D.comap g
  have hAB : A ≤ B := inf_le_inf_right _ (by
    dsimp only [A₀, B₀]
    rw [← homOfLE_comp ab hbc.le, W.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _)
  have hCD : C ≤ D := inf_le_inf_right _ (by
    dsimp only [C₀, D₀]
    rw [← homOfLE_comp hab bc.le, V.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _)
  have hsmall : (X ⊓ A).map g ≤ C := by
    rintro z ⟨x, ⟨hx, hxA⟩, rfl⟩
    obtain ⟨y, hy⟩ := hxA.1
    refine ⟨⟨(I.ψ a).hom y, ?_⟩, hx.2.2⟩
    change _ = (I.ψ c).hom x
    rw [← hy, interleaving_naturality_ψ_apply]
  have hmap : X.map g = D := by
    apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨z, hz⟩ := hy.1
      let x := (W.map (homOfLE hbc.le)).hom ((I.φ b).hom z)
      have hxy : g x = y := by
        change (I.ψ c).hom ((W.map (homOfLE hbc.le)).hom ((I.φ b).hom z)) = y
        rw [interleaving_naturality_ψ_apply, interleaving_φ_ψ_apply,
          persistenceMap_apply_comp]
        exact hz
      have hkill : x ∈ (W.map (homOfLE cd)).hom.ker := by
        have h₁ : c ≤ c + δ + δ :=
          (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
        have h₂ : c + δ + δ ≤ d + δ := add_le_add_left hcd δ
        have hk : (V.map (homOfLE hcd)).hom y = 0 := LinearMap.mem_ker.mp hy.2
        apply LinearMap.mem_ker.mpr
        rw [← hxy] at hk
        have hcomp : (W.map (homOfLE cd)).hom x =
            (I.φ d).hom ((V.map (homOfLE hcd)).hom (g x)) := by
          rw [interleaving_naturality_φ_apply]
          have htri := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.ψ_φ c)) x
          change (I.φ (c + δ)).hom (g x) = (W.map (homOfLE h₁)).hom x at htri
          rw [htri, persistenceMap_apply_comp _ h₁ h₂]
        rw [hcomp, hk, map_zero]
      refine ⟨x, ⟨⟨⟨_, rfl⟩, hkill⟩, ?_⟩, hxy⟩
      change g x ∈ D
      rwa [hxy]
  have : Module.Finite k B₀ := hW hbc
  have : Module.Finite k D₀ := hV bc
  have : Module.Finite k B :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : B ≤ B₀))
      (Submodule.inclusion_injective _)
  have : Module.Finite k D :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : D ≤ D₀))
      (Submodule.inclusion_injective _)
  have hdim := finrank_nested_subspace_le_of_map g hAB
    (inf_le_left : X ≤ B) hCD hmap hsmall
  rw [persistenceRectangleCount_eq_finrank_sub hV, persistenceRectangleCount_eq_finrank_sub hW]
  change Module.finrank k D - Module.finrank k C ≤ Module.finrank k B - Module.finrank k A
  omega

end MetricReconstruction
