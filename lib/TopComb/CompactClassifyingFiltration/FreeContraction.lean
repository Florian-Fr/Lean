module

public import TopComb.CompactClassifyingFiltration.PolyhedralApproximation
public import TopComb.GCW.Cylinder

/-!
# Free complexes of a compact Lie group with trivial homotopy groups are contractible

Let `G` be a compact Lie group and `(X, D)` a relative `G`-complex on whose complement `X ∖ D` the
group acts freely.

* `RelGCWComplex.exists_extend_of_free_of_spheresNull`: a `G`-map from `D` to a `G`-space in which
  all maps of spheres are null-homotopic extends to a `G`-map on `X`. The dimension of `(X, D)` is
  not restricted, and `G` can be any topological group.
* `RelGCWComplex.exists_extend_nonequivariant`: a map, not necessarily equivariant, from `D` to a
  space in which all maps of spheres are null-homotopic extends to `X`. It is adjoint to a `G`-map
  to the space of maps `G → W`; all maps of spheres to this space are null-homotopic since
  `G × Sᵏ` is a compact Euclidean neighbourhood retract.
* `GCWComplex.contractibleSpace_of_free`: a free `G`-complex in which all maps of spheres are
  null-homotopic is contractible.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

local notation "I" => unitInterval

namespace TopComb

universe u v

/-- The boundary of the cube is a Euclidean neighbourhood retract. -/
theorem isENR_cubeSphere (k : ℕ) : IsENR (sphere (0 : Fin k → ℝ) 1) := by
  classical
  rcases isEmpty_or_nonempty (sphere (0 : Fin k → ℝ) 1) with h | ⟨⟨y₀⟩⟩
  · exact .inl h
  have hmem : ∀ x : Fin k → ℝ, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : Fin k → ℝ) 1 := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  let r : (Fin k → ℝ) → sphere (0 : Fin k → ℝ) 1 := fun x ↦
    if hx : x ≠ 0 then ⟨_, hmem x hx⟩ else y₀
  refine isENR_of_retraction (g := ((↑) : sphere (0 : Fin k → ℝ) 1 → Fin k → ℝ))
    continuous_subtype_val (isOpen_ne (x := (0 : Fin k → ℝ))) (fun z ↦ ne_zero_of_mem_unit_sphere z)
    (r := r) ?_ fun z ↦ ?_
  · rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    have : Continuous fun x : {x : Fin k → ℝ | x ≠ 0} ↦ ‖(x : Fin k → ℝ)‖⁻¹ • (x : Fin k → ℝ) :=
      (continuous_subtype_val.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 x.2).smul continuous_subtype_val
    refine this.congr fun x ↦ ?_
    have hx : (x : Fin k → ℝ) ≠ 0 := x.2
    simp only [Function.comp_apply, Set.domRestrict_apply, r, hx, ne_eq, not_false_eq_true,
      ↓reduceDIte]
  · have hz : (z : Fin k → ℝ) ≠ 0 := ne_zero_of_mem_unit_sphere z
    refine Subtype.ext ?_
    simp only [r, hz, ne_eq, not_false_eq_true, ↓reduceDIte]
    rw [mem_sphere_zero_iff_norm.1 z.2, inv_one, one_smul]

section Coinduced

variable (G W : Type*) [TopologicalSpace G] [TopologicalSpace W]

/-- The space of all maps `G → W` with the compact-open topology, on which `G` acts by
`(g f)(a) = f(a g)`. -/
def MapsFromGroup : Type _ := C(G, W)

/-- The compact-open topology. -/
instance : TopologicalSpace (MapsFromGroup G W) := inferInstanceAs (TopologicalSpace C(G, W))

variable {G W}

/-- The value of an element of `MapsFromGroup G W`. -/
def MapsFromGroup.eval (f : MapsFromGroup G W) (a : G) : W := ContinuousMap.toFun f a

/-- The evaluation `(f, a) ↦ f(a)` is continuous for locally compact `G`. -/
theorem MapsFromGroup.continuous_eval [LocallyCompactSpace G] :
    Continuous fun p : MapsFromGroup G W × G ↦ p.1.eval p.2 :=
  ContinuousEval.continuous_eval (F := C(G, W))

/-- The map to `MapsFromGroup G W` adjoint to a map on a product with `G`. -/
def MapsFromGroup.curry {B : Type*} [TopologicalSpace B] (f : C(B × G, W)) :
    C(B, MapsFromGroup G W) := f.curry

/-- The values of the adjoint of a map `f : B × G → W`. -/
@[simp]
theorem MapsFromGroup.eval_curry {B : Type*} [TopologicalSpace B] (f : C(B × G, W)) (b : B)
    (a : G) : (curry f b).eval a = f (b, a) := rfl

/-- Two elements of `MapsFromGroup G W` with the same values are equal. -/
theorem MapsFromGroup.ext {f f' : MapsFromGroup G W} (h : ∀ a, f.eval a = f'.eval a) : f = f' :=
  ContinuousMap.ext h

/-- If `G` is a compact Euclidean neighbourhood retract and all maps of spheres to `W` are
null-homotopic, the same holds for the space of maps `G → W`. -/
theorem SpheresNull.mapsFromGroup [CompactSpace G] [LocallyCompactSpace G] (hG : IsENR G)
    (hW : ∀ k, SpheresNull W k) (k : ℕ) : SpheresNull (MapsFromGroup G W) k := fun a ↦ by
  let b : C(sphere (0 : Fin k → ℝ) 1 × G, W) :=
    ⟨fun p ↦ (a p.1).eval p.2, MapsFromGroup.continuous_eval.comp
      (by fun_prop : Continuous fun p : sphere (0 : Fin k → ℝ) 1 × G ↦ (a p.1, p.2))⟩
  obtain ⟨w, ⟨H⟩⟩ := SpheresNull.nullhomotopic_of_isENR ((isENR_cubeSphere k).prod hG) hW b
  refine ⟨MapsFromGroup.curry (.const (Unit × G) w) (), ⟨⟨MapsFromGroup.curry
    ⟨fun p : (I × sphere (0 : Fin k → ℝ) 1) × G ↦ H (p.1.1, (p.1.2, p.2)), by fun_prop⟩,
      fun x ↦ MapsFromGroup.ext fun g ↦ ?_, fun x ↦ MapsFromGroup.ext fun g ↦ ?_⟩⟩⟩
  · exact H.apply_zero _
  · exact H.apply_one _

variable [Group G] [IsTopologicalGroup G]

/-- The action `(g f)(a) = f(a g)`. -/
instance : MulAction G (MapsFromGroup G W) where
  smul g f := ContinuousMap.comp f ⟨fun a ↦ a * g, continuous_mul_const g⟩
  one_smul f := MapsFromGroup.ext fun a ↦ congrArg f.eval (mul_one a)
  mul_smul g g' f := MapsFromGroup.ext fun a ↦ congrArg f.eval (mul_assoc a g g').symm

/-- The values of `g f`. -/
@[simp]
theorem MapsFromGroup.eval_smul (g : G) (f : MapsFromGroup G W) (a : G) :
    (g • f).eval a = f.eval (a * g) := rfl

/-- The action of a locally compact group `G` on the maps `G → W` is continuous. -/
instance [LocallyCompactSpace G] : ContinuousSMul G (MapsFromGroup G W) where
  continuous_smul := (MapsFromGroup.curry (⟨fun p : (G × MapsFromGroup G W) × G ↦
    p.1.2.eval (p.2 * p.1.1), MapsFromGroup.continuous_eval.comp
      (by fun_prop : Continuous fun p : (G × MapsFromGroup G W) × G ↦ (p.1.2, p.2 * p.1.1))⟩ :
      C((G × MapsFromGroup G W) × G, W))).continuous

end Coinduced

section Extension

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X}

/-- **Extension of `G`-maps over free cells.** Let `(C, D)` be a relative `G`-complex on whose
complement `C ∖ D` the group acts freely, and `Y` a `G`-space in which all maps of spheres are
null-homotopic. Every `G`-map `κ : D → Y` extends to a `G`-map on `C`. -/
theorem RelGCWComplex.exists_extend_of_free_of_spheresNull {Y : Type*} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (K : RelGCWComplex G C D)
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) (hY : ∀ k, SpheresNull Y k)
    (κ : X → Y) (hκ : ContinuousOn κ D) (hκG : ∀ (g : G), ∀ a ∈ D, κ (g • a) = g • κ a) :
    ∃ L : X → Y, ContinuousOn L C ∧ (∀ (g : G), ∀ x ∈ C, L (g • x) = g • L x) ∧
      ∀ a ∈ D, L a = κ a := by
  have hdl : ∀ n (j : K.cell n), HasDiskLifting (fixedRestrict (G := G)
      (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) ((fun _ ↦ univ) n) (K.isotropy n j)) n := by
    intro n j
    rw [K.isotropy_eq_bot_of_free hfree n j]
    have h1 : (univ ∩ MulAction.fixedPoints (⊥ : Subgroup G) Y) = univ := by
      refine eq_univ_of_forall fun y ↦ ⟨trivial, fun g ↦ ?_⟩
      rw [Subsingleton.elim g 1, one_smul]
    have h2 : MulAction.fixedPoints (⊥ : Subgroup G) Unit = univ := eq_univ_of_forall fun _ _ ↦
      Subsingleton.elim _ _
    have h := (hY n).hasDiskLifting.homeomorph_comp
      ((Homeomorph.setCongr h1).trans (Homeomorph.Set.univ Y))
      ((Homeomorph.Set.univ Unit).symm.trans (Homeomorph.setCongr h2.symm))
    convert h using 1
    ext y
  obtain ⟨-, L, -, -, -, hLc, hLG, hLD, -, -⟩ := K.exists_extend_lift
    (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _) hdl (fun _ ↦ ()) continuousOn_const (fun _ _ _ _ ↦ rfl)
    κ hκ hκG (fun _ _ ↦ mem_univ _) (fun _ _ ↦ rfl)
  exact ⟨L, hLc, hLG, hLD⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Extension of maps over free cells.** Let `G` be a compact Lie group, `(C, D)` a relative
`G`-complex on whose complement `C ∖ D` the group acts freely, and `W` a space in which all maps of
spheres are null-homotopic. Every map `κ : D → W` extends to `C`; the maps are not assumed to be
equivariant. -/
theorem RelGCWComplex.exists_extend_nonequivariant
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {W : Type*} [TopologicalSpace W]
    (K : RelGCWComplex G C D) (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (hW : ∀ k, SpheresNull W k) (κ : X → W) (hκ : ContinuousOn κ D) :
    ∃ L : X → W, ContinuousOn L C ∧ ∀ a ∈ D, L a = κ a := by
  classical
  have := hG.t2Space
  have hENR : IsENR G := (isGENR_of_isPretransitive (X := G) hG).isENR
  obtain ⟨w⟩ := SpheresNull.zero_iff.1 (hW 0)
  have hDG : ∀ (g : G), ∀ x ∈ D, g • x ∈ D := fun g x hx ↦ K.smul_mem_base g hx
  let c : C(D, MapsFromGroup G W) := MapsFromGroup.curry ⟨fun p ↦ κ (p.2 • (p.1 : X)),
    hκ.comp_continuous (by fun_prop) fun p ↦ hDG _ _ p.1.2⟩
  let κ' : X → MapsFromGroup G W := fun x ↦
    if hx : x ∈ D then c ⟨x, hx⟩ else MapsFromGroup.curry (.const (Unit × G) w) ()
  have hκ' : ∀ x (hx : x ∈ D), κ' x = c ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  obtain ⟨L, hL, -, hLD⟩ := K.exists_extend_of_free_of_spheresNull hfree
    (SpheresNull.mapsFromGroup hENR hW) κ' (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact c.continuous.congr fun x ↦ (hκ' x x.2).symm) fun g x hx ↦ by
        rw [hκ' x hx, hκ' _ (hDG g x hx)]
        exact MapsFromGroup.ext fun a ↦ congrArg κ (smul_smul a g x)
  refine ⟨fun x ↦ (L x).eval 1, MapsFromGroup.continuous_eval.comp_continuousOn
    (hL.prodMk continuousOn_const), fun x hx ↦ ?_⟩
  change (L x).eval 1 = _
  rw [hLD x hx, hκ' x hx]
  exact congrArg κ (one_smul G x)

/-- **Contractibility.** Let `G` be a compact Lie group. A free `G`-complex in which all maps of
spheres are null-homotopic is contractible. -/
theorem GCWComplex.contractibleSpace_of_free (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : GCWComplex G (univ : Set X)) (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hX : ∀ k, SpheresNull X k) : ContractibleSpace X := by
  classical
  obtain ⟨x₀⟩ := SpheresNull.zero_iff.1 (hX 0)
  let κ : GCyl X → X := fun p ↦ if p.1 = 0 then p.2 else x₀
  have h0 : ∀ p : GCyl X, p.1 = 0 → κ p = p.2 := fun p hp ↦ ite_eq_left hp
  have h1 : ∀ p : GCyl X, p.1 = 1 → κ p = x₀ := fun p hp ↦ ite_eq_right (by
    rw [hp]
    exact one_ne_zero)
  have hκ : ContinuousOn κ (RelGCWComplex.cylBase (C := (univ : Set X)) (D := ∅)) := by
    have hsub : RelGCWComplex.cylBase (C := (univ : Set X)) (D := ∅) ⊆
        {p : GCyl X | p.1 = 0} ∪ {p : GCyl X | p.1 = 1} := by
      rintro p (⟨h, -⟩ | h)
      · exact h
      · exact h.elim
    have hc : Continuous fun p : GCyl X ↦ p.1 :=
      (continuous_fst : Continuous (Prod.fst : I × X → I))
    refine ContinuousOn.mono ?_ hsub
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr h1)
      (isClosed_eq hc continuous_const) (isClosed_eq hc continuous_const)
    exact ((continuous_snd : Continuous (Prod.snd : I × X → X)).continuousOn).congr h0
  obtain ⟨L, hL, hLD⟩ := K.cylinder.exists_extend_nonequivariant hG (fun p _ _ ↦ by
    rw [GCyl.stabilizer_eq, Subgroup.eq_bot_iff_forall]
    exact fun g hg ↦ hfree g _ hg) hX κ hκ
  have hL' : Continuous fun p : I × X ↦ L p := by
    have h : {p : GCyl X | p.2 ∈ (univ : Set X)} = univ := eq_univ_of_forall fun _ ↦ trivial
    rw [h, continuousOn_univ] at hL
    exact hL
  refine (contractible_iff_id_nullhomotopic X).2
    ⟨x₀, ⟨⟨⟨fun p ↦ L p, hL'⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · exact (hLD (0, x) (.inl ⟨.inl rfl, trivial⟩)).trans (h0 (0, x) rfl)
  · exact (hLD (1, x) (.inl ⟨.inr rfl, trivial⟩)).trans (h1 (1, x) rfl)

end Extension

end TopComb
