module

public import TopComb.TopObstruction.Ozaydin
public import TopComb.Smith.TopVanishing

@[expose] public section

/-!
# Equivariant maps to `V ∖ 0` from the top cohomology of the orbit complex

The primary obstruction in the top dimension (tom Dieck, *Transformation Groups*, II.3; used in
the proof of Theorem 6.3 of arXiv:1502.02975). Let a finite group `G` act freely and regularly
(Bredon's condition (B)) on a finite simplicial complex `K` with faces of at most `dim V + 1`
vertices, and linearly on a real vector space `V` of dimension at least two. If
`H^{dim V}(K/G; ℤ) = 0` (simplicial cohomology of the orbit complex) and, in case `K` has faces of
dimension `dim V`, every element of `G` acts on `V` with positive determinant, then there is an
equivariant map `|K| → V ∖ 0` (`TopObstruction.exists_equivariant_ne_zero_of_subsingleton`).

The invariant alternating cochains on ordered faces of `K` (`TopObstruction.IsEqv`,
`TopObstruction.IsAlt`) are the simplicial cochains of `K/G`: an invariant alternating top cochain
`c` defines a cochain `c̄` of `K/G` (its value on a cell is `c` on any ordered lift), a cocycle for
dimension reasons, so `c̄ = b̄ ∘ ∂` when `H^{dim V}(K/G; ℤ) = 0`; then
`e(x) = b̄([π x₀, …, π x_m])`, with TauCeti's chains of vertex tuples
(`OrderedSimplicialChain.tupleChain`), is an invariant alternating cochain with `δe = c` on
ordered faces (`TopObstruction.exists_cobdry_eq_of_subsingleton`). Applied to the obstruction
cochain of a generic equivariant simplexwise linear map, the bubbles of `TopObstruction.Cancel`
and the extension of `TopObstruction.Extension` give the map.
-/

noncomputable section

open Finset CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.TopObstruction

universe u

/-! ## The obstruction cochain is alternating -/

section Alternating

variable {U : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V)

theorem inside_comp_perm {Y : Fin (m + 2) → V} (π : Equiv.Perm (Fin (m + 2))) :
    Inside (Y ∘ π) ↔ Inside Y := by
  constructor
  · rintro ⟨α, hα, hα1, hαY⟩
    refine ⟨α ∘ π.symm, fun i => hα _, ?_, ?_⟩
    · rw [← hα1]
      exact Equiv.sum_comp π.symm α
    · rw [← hαY]
      exact (Equiv.sum_comp π (fun i => (α ∘ π.symm) i • Y i)).symm.trans (by simp)
  · rintro ⟨α, hα, hα1, hαY⟩
    refine ⟨α ∘ π, fun i => hα _, ?_, ?_⟩
    · rw [← hα1]
      exact Equiv.sum_comp π α
    · rw [← hαY]
      exact Equiv.sum_comp π (fun i => α i • Y i)

theorem hdet_comp_perm (Y : Fin (m + 2) → V) (π : Equiv.Perm (Fin (m + 2))) :
    hdet b (Y ∘ π) = (Equiv.Perm.sign π : ℝ) * hdet b Y := by
  have h : (Matrix.of fun i => hcoord b ((Y ∘ π) i)) =
      (Matrix.of fun i => hcoord b (Y i)).submatrix π id := by
    ext i j
    simp
  rw [hdet, h, Matrix.det_permute, hdet]

/-- The obstruction cochain of a simplexwise linear map is alternating. -/
theorem isAlt_obsTerm (K : Set (Finset U)) (y : U → V) : IsAlt (obsTerm b K y) := by
  classical
  intro x π
  simp only [obsTerm, Function.comp_apply]
  by_cases hx : FaceTuple K x
  · have hx' : FaceTuple K (x ∘ π) := (faceTuple_comp_perm π).2 hx
    by_cases hin : Inside fun i => y (x i)
    · have hin' : Inside fun i => y (x (π i)) := by
        change Inside ((fun i => y (x i)) ∘ π)
        rw [inside_comp_perm]
        exact hin
      have hd : hdet b (fun i => y (x (π i))) =
          (Equiv.Perm.sign π : ℝ) * hdet b (fun i => y (x i)) :=
        hdet_comp_perm b (fun i => y (x i)) π
      simp only [hx, hx', hin, hin', ite_true, hd]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
      · simp [h]
      · simp [h, Left.sign_neg]
    · have hin' : ¬ Inside fun i => y (x (π i)) := by
        change ¬ Inside ((fun i => y (x i)) ∘ π)
        rw [inside_comp_perm]
        exact hin
      simp [hx, hx', hin, hin']
  · have hx' : ¬ FaceTuple K (x ∘ π) := fun h' => hx ((faceTuple_comp_perm π).1 h')
    simp [hx, hx']

end Alternating

/-! ## Invariant alternating cochains and the cochains of the orbit complex -/

section Faces

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι] (K : AbstractSimplicialComplex ι)

/-- The faces of a simplicial complex as a set of finite sets, the form used by
`TopObstruction`. -/
def faceSet : Set (Finset ι) :=
  {s | s ∈ K}

theorem faceTuple_iff {k : ℕ} (x : Fin k → ι) :
    FaceTuple (faceSet K) x ↔ Function.Injective x ∧ ∃ c ∈ K, ∀ i, x i ∈ c :=
  Iff.rfl

theorem image_mem_of_faceTuple [DecidableEq ι] {k : ℕ} {x : Fin (k + 1) → ι}
    (hx : FaceTuple (faceSet K) x) : Finset.univ.image x ∈ K := by
  obtain ⟨_, c, hc, hxc⟩ := hx
  exact (K.isRelLowerSet_faces hc).2 (fun v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact hxc i) ⟨x 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

end Faces

section Regular

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι] (K : AbstractSimplicialComplex ι)
  [Smith.IsRegularAction K G]

/-- The vertices of a face lie in distinct orbits (condition (A′)). -/
theorem eq_of_orbitQuotMk_eq {s : Finset ι} (hs : s ∈ K) {v w : ι} (hv : v ∈ s) (hw : w ∈ s)
    (h : orbitQuotMk G v = orbitQuotMk G w) : v = w := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  have hgw : g • w ∈ s := by
    change g • w = v at hg
    rw [hg]
    exact hv
  have := Smith.IsRegularAction.conditionA' (K := K) (G := G) g hs w hw hgw
  change g • w = v at hg
  rw [← hg, this]

/-- A free regular action makes the faces a free complex in the sense of `AKS.FreeCx`. -/
theorem freeCx_faceSet (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) :
    AKS.FreeCx G (faceSet K) where
  nonempty _ hc := (K.isRelLowerSet_faces hc).1
  down _ hc _ hsub hne := (K.isRelLowerSet_faces hc).2 hsub hne
  inv g _ hc := Smith.IsRegularAction.toIsSimplicialAction.smul_mem g hc
  free g c hc hgc := by
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hc).1
    have hgv : g • v ∈ c := by
      rw [← hgc]
      exact Finset.mem_map_of_mem _ hv
    exact hfree g v (Smith.IsRegularAction.conditionA' (K := K) (G := G) g hc v hv hgv)

/-- Two ordered faces with the same orbits differ by one group element. -/
theorem exists_smul_eq_of_faceTuple [DecidableEq ι]
    [DecidableEq (MulAction.orbitRel.Quotient G ι)] {k : ℕ} {x x' : Fin (k + 1) → ι}
    (hx : FaceTuple (faceSet K) x) (hx' : FaceTuple (faceSet K) x')
    (h : ∀ i, orbitQuotMk G (x i) = orbitQuotMk G (x' i)) :
    ∃ g : G, ∀ i, g • x i = x' i := by
  have hs := image_mem_of_faceTuple K hx
  have ht := image_mem_of_faceTuple K hx'
  have himg : (Finset.univ.image x).image (orbitQuotMk G) =
      (Finset.univ.image x').image (orbitQuotMk G) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun i _ => h i
  obtain ⟨g, hg⟩ := Smith.ConditionB.exists_smul_eq_of_image_eq
    (Smith.IsRegularAction.conditionB (K := K) (G := G) ⊤) hs ht himg
  refine ⟨g, fun i => ?_⟩
  have hmem : g • x i ∈ Finset.univ.image x' := by
    rw [← hg]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine eq_of_orbitQuotMk_eq (G := G) K ht hmem (Finset.mem_image_of_mem _ (Finset.mem_univ i)) ?_
  rw [← h i]
  exact (Quotient.sound ⟨g, rfl⟩ : orbitQuotMk G (g • x i) = orbitQuotMk G (x i))

end Regular

section Lift

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι] (K : AbstractSimplicialComplex ι)
  [LinearOrder (MulAction.orbitRel.Quotient G ι)]

/-- Every cell of `K/G` has an ordered lift to a face of `K`. -/
theorem exists_lift (n : ℕ) (d : RealizationCell (K.quotient G) n) :
    ∃ x : Fin (n + 1) → ι, FaceTuple (faceSet K) x ∧
      ∀ i, orbitQuotMk G (x i) = d.vertexEmbedding i := by
  classical
  obtain ⟨σ, hσ, hσd⟩ := mem_quotient_iff_image.mp d.1.2
  have hmem : ∀ i, ∃ v ∈ σ, orbitQuotMk G v = d.vertexEmbedding i := fun i => by
    have := d.vertexEmbedding_mem i
    rw [← hσd] at this
    exact Finset.mem_image.mp this
  choose x hxσ hxd using hmem
  refine ⟨x, ⟨fun i j hij => ?_, σ, hσ, hxσ⟩, hxd⟩
  have := congrArg (orbitQuotMk G) hij
  rw [hxd, hxd] at this
  exact d.vertexEmbedding.injective this

/-- The chosen ordered lift of a cell of `K/G`. -/
def cellLift {n : ℕ} (d : RealizationCell (K.quotient G) n) : Fin (n + 1) → ι :=
  (exists_lift K n d).choose

theorem faceTuple_cellLift {n : ℕ} (d : RealizationCell (K.quotient G) n) :
    FaceTuple (faceSet K) (cellLift K d) :=
  (exists_lift K n d).choose_spec.1

theorem orbitQuotMk_cellLift {n : ℕ} (d : RealizationCell (K.quotient G) n) (i : Fin (n + 1)) :
    orbitQuotMk G (cellLift K d i) = d.vertexEmbedding i :=
  (exists_lift K n d).choose_spec.2 i

end Lift

section Coboundary

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι] (K : AbstractSimplicialComplex ι)
  [Smith.IsRegularAction K G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]

theorem intCoeff_smul_down (z : ℤ) (a : ↑(Smith.intCoeff.{u})) : (z • a).down = z * a.down := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => simp [add_smul, add_mul]
  | pred n ih => simp [sub_smul, sub_mul]

/-- **Top cochains of `K` are coboundaries** when the top cohomology of `K/G` vanishes: an
invariant alternating cochain `c` on ordered `(m + 1)`-faces of a complex of dimension at most
`m + 1` is the coboundary on ordered faces of an invariant alternating cochain, if
`H^{m+1}(K/G; ℤ) = 0`. -/
theorem exists_cobdry_eq_of_subsingleton [DecidableEq ι] {m : ℕ}
    (hdim : ∀ s ∈ K, s.card ≤ m + 2)
    (hcoh : Subsingleton (Smith.relCohomology (K.quotient G) ⊥ ℤ Smith.intCoeff.{u} (m + 1)))
    {c : (Fin (m + 2) → ι) → ℤ} (hc : IsEqv (⊤ : Subgroup G) 1 c) (hca : IsAlt c) :
    ∃ e : (Fin (m + 1) → ι) → ℤ, IsEqv (⊤ : Subgroup G) 1 e ∧ IsAlt e ∧
      ∀ x, FaceTuple (faceSet K) x → cobdry e x = c x := by
  classical
  set K' := K.quotient G
  -- the cochain `c̄` of `K/G`
  let cbar : Smith.RelChain K' ⊥ ℤ (m + 1) →ₗ[ℤ] ULift.{u} ℤ :=
    Finsupp.linearCombination ℤ fun d => ⟨c (cellLift K d.cell)⟩
  have hcbar : cbar ∘ₗ Smith.RelChain.boundary ℤ (m + 1) = 0 := by
    have : Subsingleton (Smith.RelChain K' ⊥ ℤ (m + 2)) :=
      Smith.subsingleton_relChain (L := ⊥) ℤ (Smith.card_le_of_mem_quotient hdim) le_rfl
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  obtain ⟨bbar, hb⟩ := (Smith.subsingleton_relCohomology_succ_iff K' ⊥ ℤ Smith.intCoeff.{u}
    m).mp hcoh cbar hcbar
  -- `b̄` on ordered chains
  let btil : OrderedSimplicialChain K' ℤ m →ₗ[ℤ] ULift.{u} ℤ :=
    bbar ∘ₗ (Smith.RelChain.botLinearEquiv (K := K') ℤ m).symm.toLinearMap
  have hproj : ∀ y : OrderedSimplicialChain K' ℤ (m + 1),
      Smith.RelChain.proj ℤ ⊥ m (OrderedSimplicialChain.boundary ℤ m y) =
        Smith.RelChain.boundary ℤ m (Smith.RelChain.proj ℤ ⊥ (m + 1) y) := fun y => by
    have h1 := LinearMap.congr_fun (Smith.RelChain.incl_comp_boundary_bot (K := K') ℤ m)
      (Smith.RelChain.proj ℤ ⊥ (m + 1) y)
    have h2 : Smith.RelChain.incl ℤ (m + 1) (Smith.RelChain.proj ℤ ⊥ (m + 1) y) = y :=
      (Smith.RelChain.botLinearEquiv (K := K') ℤ (m + 1)).apply_symm_apply y
    simp only [LinearMap.comp_apply, h2] at h1
    rw [← h1]
    exact Smith.RelChain.proj_incl _
  have hbtil : ∀ y : OrderedSimplicialChain K' ℤ (m + 1),
      btil (OrderedSimplicialChain.boundary ℤ m y) =
        cbar (Smith.RelChain.proj ℤ ⊥ (m + 1) y) := fun y => by
    change bbar (Smith.RelChain.proj ℤ ⊥ m (OrderedSimplicialChain.boundary ℤ m y)) = _
    rw [hproj, ← hb]
    rfl
  -- the cochain `e`
  let π : ι → MulAction.orbitRel.Quotient G ι := orbitQuotMk G
  refine ⟨fun x => (btil (OrderedSimplicialChain.tupleChain ℤ (π ∘ x))).down, ?_, ?_, ?_⟩
  · intro g _ x
    have : (π ∘ fun i => g • x i) = π ∘ x :=
      funext fun i => (Quotient.sound ⟨g, rfl⟩ : orbitQuotMk G (g • x i) = orbitQuotMk G (x i))
    simp only [this, MonoidHom.one_apply, Units.val_one, one_mul]
  · intro x σ
    change (btil (OrderedSimplicialChain.tupleChain ℤ ((π ∘ x) ∘ σ))).down = _
    rw [OrderedSimplicialChain.tupleChain_comp_perm, Units.smul_def, map_zsmul,
      intCoeff_smul_down]
  · intro x hx
    have himg : Finset.univ.image (π ∘ x) ∈ K' := by
      rw [← Finset.image_image]
      exact mem_quotient_iff_image.mpr ⟨_, image_mem_of_faceTuple K hx, rfl⟩
    have hinj : Function.Injective (π ∘ x) := by
      intro i j hij
      have ⟨hxinj, s, hs, hxs⟩ := hx
      exact hxinj (eq_of_orbitQuotMk_eq (G := G) K hs (hxs i) (hxs j) hij)
    -- the coboundary is `c̄` on the cell of `π ∘ x`
    have hcob : cobdry (fun x => (btil (OrderedSimplicialChain.tupleChain ℤ (π ∘ x))).down) x =
        (cbar (Smith.RelChain.proj ℤ ⊥ (m + 1)
          (OrderedSimplicialChain.tupleChain ℤ (π ∘ x)))).down := by
      rw [← hbtil, OrderedSimplicialChain.boundary_tupleChain (by convert himg), map_sum]
      simp only [cobdry, map_zsmul]
      have hsum : ∀ f : Fin (m + 2) → ↑(Smith.intCoeff.{u}), (∑ j, f j).down = ∑ j, (f j).down :=
        fun f => map_sum (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ) f Finset.univ
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intCoeff_smul_down]
      rfl
    rw [hcob]
    obtain ⟨d, σ, hdσ⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj (by convert himg)
    rw [hdσ, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul,
      Smith.RelChain.proj_single_of_notMem (by exact fun h => h.elim)]
    simp only [cbar, map_zsmul, Finsupp.linearCombination_single, one_smul]
    -- `c x = sign σ · c (lift of d)`
    set x₀ : Fin (m + 2) → ι := x ∘ σ.symm with hx₀
    have hxx₀ : x = x₀ ∘ σ := by
      rw [hx₀, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    have hx₀f : FaceTuple (faceSet K) x₀ := by
      rw [hx₀]
      exact (faceTuple_comp_perm σ.symm).2 hx
    have hx₀d : ∀ i, orbitQuotMk G (x₀ i) = d.vertexEmbedding i := fun i => by
      have := congrFun hdσ (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      exact this
    obtain ⟨g, hg⟩ := exists_smul_eq_of_faceTuple K (faceTuple_cellLift K d) hx₀f
      fun i => by rw [orbitQuotMk_cellLift, hx₀d]
    have hcx₀ : c x₀ = c (cellLift K d) := by
      have := hc g (Subgroup.mem_top g) (cellLift K d)
      rw [show (fun i => g • cellLift K d i) = x₀ from funext hg] at this
      simpa using this
    rw [hxx₀, hca, hcx₀, intCoeff_smul_down]

end Coboundary

/-! ## Existence of equivariant maps -/

section Existence

/-- If every element acts with positive determinant, the orientation character is trivial. -/
theorem chiDet_eq_one {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : G →* (V ≃L[ℝ] V))
    (h : ∀ g, 0 < LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V)) : chiDet ρ = 1 :=
  MonoidHom.ext fun g => by
    simp only [chiDet, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply]
    exact ite_eq_left (h g)

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [Fintype G]
  [MulAction G ι] (K : AbstractSimplicialComplex ι) [Smith.IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)]

/-- **Equivariant maps to `V ∖ 0` in the top dimension from cohomology**: a finite group `G` acts
freely and regularly on a finite simplicial complex `K` whose faces have at most `dim V + 1`
vertices, and linearly on `V`, `dim V ≥ 2`. If `H^{dim V}(K/G; ℤ) = 0` and, when `K` has faces
of dimension `dim V`, every element of `G` acts on `V` with positive determinant, then there is
an equivariant map `|K| → V ∖ 0`. -/
theorem exists_equivariant_ne_zero_of_subsingleton
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : 2 ≤ Module.finrank ℝ V) (ρ : G →* (V ≃L[ℝ] V))
    (hdim : ∀ s ∈ K, s.card ≤ Module.finrank ℝ V + 1)
    (hdet : (∃ s ∈ K, Module.finrank ℝ V + 1 ≤ s.card) →
      ∀ g, 0 < LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V))
    (hcoh : Subsingleton (Smith.relCohomology (K.quotient G) ⊥ ℤ Smith.intCoeff.{u}
      (Module.finrank ℝ V))) :
    ∃ f : (ι → ℝ) → V, ContinuousOn f (Realization (faceSet K)) ∧
      (∀ p ∈ Realization (faceSet K), f p ≠ 0) ∧
      ∀ (g : G), ∀ p ∈ Realization (faceSet K), f (AKS.pAct g p) = ρ g (f p) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ V = m + 1 := ⟨Module.finrank ℝ V - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  let b : Module.Basis (Fin (m + 1)) ℝ V := Module.finBasisOfFinrankEq ℝ V hm
  have hK := freeCx_faceSet K hfree
  have htr : ∀ c ∈ faceSet K, ∀ u ∈ c, ∀ g : G, g • u ∈ c → g • u = u :=
    fun c hc u hu g hgu => Smith.IsRegularAction.conditionA' (K := K) (G := G) g hc u hu hgu
  obtain ⟨y, hy, hlin, haff, -⟩ := exists_generic b ρ hK htr ∅ (by simp)
  -- a cochain whose coboundary is the obstruction cochain
  obtain ⟨e, he, hea, hce⟩ : ∃ e : (Fin (m + 1) → ι) → ℤ, IsEqv ⊤ (chiDet ρ) e ∧ IsAlt e ∧
      ∀ x : Fin (m + 2) → ι, FaceTuple (faceSet K) x →
        cobdry e x = obsTerm b (faceSet K) y x := by
    by_cases htop : ∃ s ∈ K, Module.finrank ℝ V + 1 ≤ s.card
    · have hχ := chiDet_eq_one ρ (hdet htop)
      have hobs : IsEqv (⊤ : Subgroup G) 1 (obsTerm b (faceSet K) y) :=
        hχ ▸ isEqv_obsTerm b ρ hK hy
      rw [hχ]
      rw [hm] at hdim hcoh
      exact exists_cobdry_eq_of_subsingleton K hdim hcoh hobs (isAlt_obsTerm b _ y)
    · refine ⟨0, fun g _ x => by simp, fun x π => by simp, fun x hx => ?_⟩
      exfalso
      apply htop
      obtain ⟨hinj, c, hc, hxc⟩ := hx
      refine ⟨c, hc, ?_⟩
      have hsub : Finset.univ.image x ⊆ c := fun v hv => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        exact hxc i
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
      omega
  obtain ⟨Φ, hΦc, hΦ0, hΦe, hobs⟩ := exists_map_obs_eq_zero b hm1 ρ hK hy hlin haff he hea hce
  exact exists_equivariant_extension (b' := b) hm1 hK (fun c hc => by have := hdim c hc; omega)
    ρ hΦc.continuousOn hΦ0 (fun g p _ => hΦe g p)
    fun c hc x hx hxc => hobs x ⟨hx, c, hc, fun i => (hxc (x i)).2 ⟨i, rfl⟩⟩

end Existence

end TopComb.TopObstruction
