module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.CubeSphere
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Group
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# Pointed equivariant homotopy sets as homotopy groups of mapping spaces

Let `X` be a pointed `G`-space and `V` a locally compact Hausdorff space with an action of `G`. Let
`M(X)` be the space of pointed `G`-maps `S^V → X` with the compact-open topology
(`TopComb.BasedMapSpace`). Since `S^{n+V}` is a quotient of `Iⁿ × S^V`, the pointed `G`-homotopy
classes of maps `S^{n+V} → X` are the elements of the homotopy group `π_n(M(X))`
(`TopComb.cubeClassesEquiv`).

For a `G`-invariant subset `A` of `X` which contains the base point, a map of pairs
`(I ∧ S, ∂I ∧ S) → (X, A)`, where `0` is the base point of `I`, is given by a map `I × S → X` which
sends `0 × S ∪ I × s₀` to the base point and `1 × S` into `A` (`TopComb.ConeMap`). Their homotopy
classes form the set `TopComb.ConeClasses`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval TauCeti CategoryTheory
open scoped Topology.Homotopy

universe u v w

namespace TopComb

/-! ### The space of pointed `G`-maps -/

section MapSpace

variable (G : Type*) [Group G] {S : Type*} [TopologicalSpace S] [MulAction G S] {X Y : Type*}
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

/-- The space of pointed `G`-maps `S → X` with the compact-open topology. -/
abbrev BasedMapSpace (s₀ : S) (x₀ : X) : Type _ :=
  {f : C(S, X) // (∀ (g : G) s, f (g • s) = g • f s) ∧ f s₀ = x₀}

variable {G} {s₀ : S} {x₀ : X} {y₀ : Y}

/-- The constant map as a point of the space of pointed `G`-maps. -/
def BasedMapSpace.base (s₀ : S) (hx₀ : ∀ g : G, g • x₀ = x₀) : BasedMapSpace G s₀ x₀ :=
  ⟨ContinuousMap.const S x₀, fun g _ ↦ (hx₀ g).symm, rfl⟩

@[simp]
theorem BasedMapSpace.base_apply (hx₀ : ∀ g : G, g • x₀ = x₀) (s : S) :
    (BasedMapSpace.base s₀ hx₀).1 s = x₀ := rfl

theorem BasedMapSpace.ext {f f' : BasedMapSpace G s₀ x₀} (h : ∀ s, f.1 s = f'.1 s) : f = f' :=
  Subtype.ext (ContinuousMap.ext h)

/-- Composition with a pointed `G`-map `X → Y`, as a map of the spaces of pointed `G`-maps. -/
def BasedMapSpace.postcomp (s₀ : S) (φ : PointedEquivariantMap G X Y x₀ y₀) :
    C(BasedMapSpace G s₀ x₀, BasedMapSpace G s₀ y₀) where
  toFun f := ⟨φ.1.toContinuousMap.comp f.1,
    fun g s ↦ (congrArg φ.1 (f.2.1 g s)).trans (φ.1.map_smul g _),
    (congrArg φ.1 f.2.2).trans φ.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val) _

@[simp]
theorem BasedMapSpace.postcomp_apply (φ : PointedEquivariantMap G X Y x₀ y₀)
    (f : BasedMapSpace G s₀ x₀) (s : S) : (BasedMapSpace.postcomp s₀ φ f).1 s = φ.1 (f.1 s) := rfl

theorem BasedMapSpace.postcomp_base (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)
    (φ : PointedEquivariantMap G X Y x₀ y₀) :
    BasedMapSpace.postcomp s₀ φ (BasedMapSpace.base s₀ hx₀) = BasedMapSpace.base s₀ hy₀ :=
  BasedMapSpace.ext fun _ ↦ φ.2

/-- The family of pointed `G`-maps which is adjoint to a map on a product. -/
def BasedMapSpace.curry {T : Type*} [TopologicalSpace T] (F : C(T × S, X))
    (hF : ∀ t (g : G) s, F (t, g • s) = g • F (t, s)) (h₀ : ∀ t, F (t, s₀) = x₀) :
    C(T, BasedMapSpace G s₀ x₀) :=
  ⟨fun t ↦ ⟨F.curry t, hF t, h₀ t⟩, F.curry.continuous.subtype_mk _⟩

@[simp]
theorem BasedMapSpace.curry_apply {T : Type*} [TopologicalSpace T] (F : C(T × S, X))
    (hF : ∀ t (g : G) s, F (t, g • s) = g • F (t, s)) (h₀ : ∀ t, F (t, s₀) = x₀) (t : T) (s : S) :
    (BasedMapSpace.curry F hF h₀ t).1 s = F (t, s) := rfl

theorem BasedMapSpace.continuous_eval [LocallyCompactSpace S] {T : Type*} [TopologicalSpace T]
    {F : T → BasedMapSpace G s₀ x₀} (hF : Continuous F) {s : T → S} (hs : Continuous s) :
    Continuous fun t ↦ (F t).1 (s t) :=
  ContinuousEval.continuous_eval.comp ((continuous_subtype_val.comp hF).prodMk hs)

end MapSpace

/-! ### Maps on `S^{n+V}` -/

section Descent

variable {G : Type*} {V : Type*} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V] {n : ℕ}
  {X : Type*} [TopologicalSpace X]

/-- A family of maps on `Iⁿ × S^V`, each of which is constant on `∂Iⁿ × S^V ∪ Iⁿ × ∞`, defines a
family of maps on `S^{n+V}`. -/
theorem exists_descend_cubeSphere {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (F : C(T × ((Fin n → I) × OnePoint V), X)) (c : T → X)
    (h₁ : ∀ t, ∀ x ∈ Cube.boundary (Fin n), ∀ s, F (t, (x, s)) = c t)
    (h₂ : ∀ t x, F (t, (x, ∞)) = c t) :
    ∃ F' : C(T × AddSphere G V n, X), ∀ t x s, F' (t, cubeSphere G x s) = F (t, (x, s)) := by
  have hq := isCollapse_cubeSphere (G := G) (V := V) (n := n)
  have h : ∀ t, ∀ p ∈ {p : (Fin n → I) × OnePoint V | p.1 ∈ Cube.boundary (Fin n) ∨ p.2 = ∞},
      F (t, p) = c t := by
    rintro t ⟨x, s⟩ (hx | hs)
    · exact h₁ t x hx s
    · obtain rfl : s = ∞ := hs
      exact h₂ t x
  exact ⟨⟨fun p ↦ hq.desc (fun q ↦ F (p.1, q)) p.2, hq.continuous_desc h F.continuous⟩,
    fun t x s ↦ hq.desc_apply (h t) (x, s)⟩

end Descent

/-! ### Absolute classes -/

section Absolute

variable {G : Type*} [Group G] {V : Type*} [TopologicalSpace V] [T2Space V]
  [LocallyCompactSpace V] [MulAction G V] {n : ℕ} {N : Type*} {X Y : Type*} [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {x₀ : X} {y₀ : Y}

/-- The cube in the space of pointed `G`-maps `S^V → X` which belongs to a pointed `G`-map
`f : S^{n+V} → X`: it sends `x ∈ I^N` to the map `s ↦ f([x, s])`. Here the coordinates of the cube
are numbered by a set `N` with `n` elements. -/
def toCubes (e : N ≃ Fin n) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (f : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀) :
    Ω^ N (BasedMapSpace G (∞ : OnePoint V) x₀) (BasedMapSpace.base ∞ hx₀) :=
  ⟨BasedMapSpace.curry (T := I^N)
      ⟨fun p ↦ f.1 (cubeSphere G (fun i ↦ p.1 (e.symm i)) p.2),
        f.1.continuous.comp (continuous_cubeSphere.comp
          (by fun_prop : Continuous fun p : (I^N) × OnePoint V ↦
            ((fun i ↦ p.1 (e.symm i) : Fin n → I), p.2)))⟩
      (fun x g s ↦ (congrArg f.1 (cubeSphere_smul g _ s)).trans (f.1.map_smul g _))
      fun x ↦ (congrArg f.1 (cubeSphere_infty _)).trans f.2,
    fun x ⟨i, hi⟩ ↦ BasedMapSpace.ext fun s ↦
      (congrArg f.1 (cubeSphere_of_mem_boundary ⟨e i, by simpa using hi⟩ s)).trans f.2⟩

@[simp]
theorem toCubes_apply (e : N ≃ Fin n) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (f : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀) (x : I^N) (s : OnePoint V) :
    (toCubes e hx₀ f x).1 s = f.1 (cubeSphere G (fun i ↦ x (e.symm i)) s) := rfl

theorem toCubes_homotopic (e : N ≃ Fin n) (hx₀ : ∀ g : G, g • x₀ = x₀)
    {f f' : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀}
    (h : PointedEquivariantHomotopic f f') :
    GenLoop.Homotopic (toCubes e hx₀ f) (toCubes e hx₀ f') := by
  obtain ⟨K, hK⟩ := h
  refine ⟨{
    toContinuousMap := BasedMapSpace.curry (T := I × (I^N))
      ⟨fun p ↦ K (p.1.1, cubeSphere G (fun i ↦ p.1.2 (e.symm i)) p.2),
        K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_cubeSphere.comp
          (by fun_prop : Continuous fun p : (I × (I^N)) × OnePoint V ↦
            ((fun i ↦ p.1.2 (e.symm i) : Fin n → I), p.2))))⟩
      (fun x g s ↦ (congrArg (fun z ↦ K (x.1, z)) (cubeSphere_smul g _ s)).trans
        (K.map_smul x.1 g _))
      fun x ↦ (congrArg (fun z ↦ K (x.1, z)) (cubeSphere_infty _)).trans (hK _)
    map_zero_left := fun x ↦ BasedMapSpace.ext fun s ↦ K.apply_zero _
    map_one_left := fun x ↦ BasedMapSpace.ext fun s ↦ K.apply_one _
    prop' := fun t x ⟨i, hi⟩ ↦ BasedMapSpace.ext fun s ↦ ?_ }⟩
  have h1 : cubeSphere G (fun i ↦ x (e.symm i)) s = ∞ :=
    cubeSphere_of_mem_boundary ⟨e i, by simpa using hi⟩ s
  change K (t, cubeSphere G (fun i ↦ x (e.symm i)) s) =
    f.1 (cubeSphere G (fun i ↦ x (e.symm i)) s)
  rw [h1, hK]
  exact f.2.symm

theorem homotopic_of_toCubes (e : N ≃ Fin n) (hx₀ : ∀ g : G, g • x₀ = x₀)
    {f f' : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀}
    (h : GenLoop.Homotopic (toCubes e hx₀ f) (toCubes e hx₀ f')) :
    PointedEquivariantHomotopic f f' := by
  obtain ⟨H⟩ := h
  have hH : ∀ t, ∀ x ∈ Cube.boundary N, H (t, x) = BasedMapSpace.base ∞ hx₀ := fun t x hx ↦
    (H.eq_fst t hx).trans ((toCubes e hx₀ f).2 x hx)
  obtain ⟨F, hF⟩ := exists_descend_cubeSphere (G := G) (T := I)
    ⟨fun p : I × ((Fin n → I) × OnePoint V) ↦ (H (p.1, fun i ↦ p.2.1 (e i))).1 p.2.2,
      BasedMapSpace.continuous_eval (H.continuous.comp (by fun_prop :
        Continuous fun p : I × ((Fin n → I) × OnePoint V) ↦
          (p.1, (fun i ↦ p.2.1 (e i) : I^N)))) (by fun_prop)⟩ (fun _ ↦ x₀)
    (fun t x ⟨i, hi⟩ s ↦ by
      change (H (t, fun i ↦ x (e i))).1 s = x₀
      rw [hH t _ ⟨e.symm i, by simpa using hi⟩]
      rfl)
    fun t x ↦ (H (t, _)).2.2
  have hF' : ∀ t x s, F (t, cubeSphere G x s) = (H (t, fun i ↦ x (e i))).1 s := hF
  refine ⟨⟨⟨F, fun z ↦ ?_, fun z ↦ ?_⟩, fun t g z ↦ ?_⟩, fun t ↦ ?_⟩
  · obtain ⟨x, s, rfl⟩ := exists_cubeSphere_eq z
    refine (hF' 0 x s).trans ?_
    rw [H.apply_zero]
    exact (toCubes_apply e hx₀ f _ s).trans (by simp)
  · obtain ⟨x, s, rfl⟩ := exists_cubeSphere_eq z
    refine (hF' 1 x s).trans ?_
    rw [H.apply_one]
    exact (toCubes_apply e hx₀ f' _ s).trans (by simp)
  · obtain ⟨x, s, rfl⟩ := exists_cubeSphere_eq z
    change F (t, g • cubeSphere G x s) = g • F (t, cubeSphere G x s)
    rw [← cubeSphere_smul, hF', hF']
    exact (H (t, _)).2.1 g s
  · have := hF' t (fun _ ↦ 0) ∞
    rw [cubeSphere_infty] at this
    exact this.trans (H (t, _)).2.2

theorem exists_toCubes_eq (e : N ≃ Fin n) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (γ : Ω^ N (BasedMapSpace G (∞ : OnePoint V) x₀) (BasedMapSpace.base ∞ hx₀)) :
    ∃ f : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀, toCubes e hx₀ f = γ := by
  obtain ⟨F, hF⟩ := exists_descend_cubeSphere (G := G) (T := Unit)
    ⟨fun p : Unit × ((Fin n → I) × OnePoint V) ↦ (γ fun i ↦ p.2.1 (e i)).1 p.2.2,
      BasedMapSpace.continuous_eval ((map_continuous γ).comp (by fun_prop :
        Continuous fun p : Unit × ((Fin n → I) × OnePoint V) ↦ (fun i ↦ p.2.1 (e i) : I^N)))
        (by fun_prop)⟩ (fun _ ↦ x₀)
    (fun t x ⟨i, hi⟩ s ↦ by
      change (γ fun i ↦ x (e i)).1 s = x₀
      rw [GenLoop.boundary γ _ ⟨e.symm i, by simpa using hi⟩]
      rfl)
    fun t x ↦ (γ _).2.2
  have hF' : ∀ x s, F ((), cubeSphere G x s) = (γ fun i ↦ x (e i)).1 s := hF ()
  refine ⟨⟨⟨⟨fun z ↦ F ((), z), by fun_prop⟩, fun g z ↦ ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨x, s, rfl⟩ := exists_cubeSphere_eq z
    change F ((), g • cubeSphere G x s) = g • F ((), cubeSphere G x s)
    rw [← cubeSphere_smul, hF', hF']
    exact (γ _).2.1 g s
  · have := hF' (fun _ ↦ 0) ∞
    rw [cubeSphere_infty] at this
    exact this.trans (γ _).2.2
  · refine GenLoop.ext _ _ fun x ↦ BasedMapSpace.ext fun s ↦ (hF' _ s).trans ?_
    simp

/-- **The pointed `G`-homotopy classes of maps `S^{n+V} → X` are the elements of the homotopy group
`π_n` of the space of pointed `G`-maps `S^V → X`.** The coordinates of the cube are numbered by a
set `N` with `n` elements. -/
def cubeClassesEquiv (e : N ≃ Fin n) (hx₀ : ∀ g : G, g • x₀ = x₀) :
    PointedEquivariantHomotopyClasses G (AddSphere G V n) X ∞ x₀ ≃
      HomotopyGroup N (BasedMapSpace G (∞ : OnePoint V) x₀) (BasedMapSpace.base ∞ hx₀) :=
  Equiv.ofBijective
    (Quotient.map (toCubes e hx₀) fun _ _ h ↦ toCubes_homotopic e hx₀ h) <| by
    constructor
    · rintro ⟨f⟩ ⟨f'⟩ h
      exact Quotient.sound (homotopic_of_toCubes e hx₀ (Quotient.exact h))
    · rintro ⟨γ⟩
      obtain ⟨f, rfl⟩ := exists_toCubes_eq e hx₀ γ
      exact ⟨Quotient.mk _ f, rfl⟩

theorem cubeClassesEquiv_mk (e : N ≃ Fin n) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (f : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀) :
    cubeClassesEquiv e hx₀ (.mk f) = ⟦toCubes e hx₀ f⟧ := rfl

/-- The bijections for two numberings of the coordinates differ by the change of the numbering. -/
theorem congrEquiv_cubeClassesEquiv {N' : Type*} (e : N ≃ Fin n) (e' : N' ≃ Fin n)
    (hx₀ : ∀ g : G, g • x₀ = x₀)
    (a : PointedEquivariantHomotopyClasses G (AddSphere G V n) X ∞ x₀) :
    HomotopyGroup.congrEquiv (e.trans e'.symm) (cubeClassesEquiv e hx₀ a) =
      cubeClassesEquiv e' hx₀ a := by
  induction a using Quotient.inductionOn with | h f => ?_
  change HomotopyGroup.congrEquiv (e.trans e'.symm) ⟦toCubes e hx₀ f⟧ = ⟦toCubes e' hx₀ f⟧
  rw [HomotopyGroup.congrEquiv_mk]
  exact congrArg _ (GenLoop.ext _ _ fun x ↦ BasedMapSpace.ext fun s ↦ by
    rw [GenLoop.congr_apply]
    simp)

end Absolute

/-! ### Relative classes -/

section Relative

variable (G : Type*) [Group G] {S : Type*} [TopologicalSpace S] [MulAction G S] {X Y : Type*}
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

/-- The condition on a map `f : I × S → X` to be equivariant, to send `0 × S` and `I × s₀` to the
base point `a₀`, and to send `1 × S` into `A`: such maps are the pointed `G`-maps of pairs
`(I ∧ S, ∂I ∧ S) → (X, A)`, where `0` is the base point of `I`. -/
def IsConeMap (s₀ : S) (A : SubMulAction G X) (a₀ : A) (f : C(I × S, X)) : Prop :=
  (∀ (g : G) t s, f (t, g • s) = g • f (t, s)) ∧ (∀ s, f (0, s) = a₀) ∧ (∀ t, f (t, s₀) = a₀) ∧
    ∀ s, f (1, s) ∈ A

variable {G}

/-- The pointed `G`-maps of pairs `(I ∧ S, ∂I ∧ S) → (X, A)`, given as maps on `I × S`. -/
def ConeMap (s₀ : S) (A : SubMulAction G X) (a₀ : A) : Type _ :=
  {f : C(I × S, X) // IsConeMap G s₀ A a₀ f}

/-- Two pointed `G`-maps of pairs `(I ∧ S, ∂I ∧ S) → (X, A)` are homotopic if they are homotopic
through such maps. -/
def ConeMap.setoid (s₀ : S) (A : SubMulAction G X) (a₀ : A) : Setoid (ConeMap s₀ A a₀) where
  r f f' := f.1.HomotopicWith f'.1 (IsConeMap G s₀ A a₀)
  iseqv := ⟨fun f ↦ .refl f.1 f.2, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

/-- The set `[I ∧ S, ∂I ∧ S; X, A]⁰_G` of homotopy classes of pointed `G`-maps of pairs, where `0`
is the base point of the interval `I`. -/
def ConeClasses (s₀ : S) (A : SubMulAction G X) (a₀ : A) : Type _ :=
  Quotient (ConeMap.setoid s₀ A a₀)

/-- The class of a pointed `G`-map of pairs. -/
def ConeClasses.mk {s₀ : S} {A : SubMulAction G X} {a₀ : A} (f : ConeMap s₀ A a₀) :
    ConeClasses s₀ A a₀ := Quotient.mk _ f

variable {s₀ : S} {A : SubMulAction G X} {a₀ : A} {B : SubMulAction G Y} {b₀ : B}

theorem ConeClasses.mk_eq_mk_iff {f f' : ConeMap s₀ A a₀} :
    ConeClasses.mk f = ConeClasses.mk f' ↔ f.1.HomotopicWith f'.1 (IsConeMap G s₀ A a₀) :=
  Quotient.eq

theorem ConeClasses.mk_surjective :
    Function.Surjective (ConeClasses.mk : ConeMap s₀ A a₀ → ConeClasses s₀ A a₀) :=
  Quotient.mk_surjective

/-- Composition of a map of pairs `(I ∧ S, ∂I ∧ S) → (X, A)` with a pointed `G`-map
`(X, A) → (Y, B)`. -/
theorem IsConeMap.comp {f : C(I × S, X)} (hf : IsConeMap G s₀ A a₀ f)
    (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    IsConeMap G s₀ B b₀ (φ.1.toContinuousMap.comp f) :=
  ⟨fun g t s ↦ (congrArg φ.1 (hf.1 g t s)).trans (φ.1.map_smul g _),
    fun s ↦ (congrArg φ.1 (hf.2.1 s)).trans φ.2,
    fun t ↦ (congrArg φ.1 (hf.2.2.1 t)).trans φ.2, fun s ↦ hφ _ (hf.2.2.2 s)⟩

/-- The map `[I ∧ S, ∂I ∧ S; X, A]⁰_G → [I ∧ S, ∂I ∧ S; Y, B]⁰_G` induced by a pointed `G`-map of
pairs. -/
def ConeClasses.map (s₀ : S) (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    ConeClasses s₀ A a₀ → ConeClasses s₀ B b₀ :=
  Quotient.map (fun f ↦ ⟨φ.1.toContinuousMap.comp f.1, f.2.comp φ hφ⟩) fun _ _ ⟨H⟩ ↦
    ⟨{ toFun := fun p ↦ φ.1 (H p)
       continuous_toFun := φ.1.continuous.comp H.continuous
       map_zero_left := fun x ↦ congrArg φ.1 (H.apply_zero x)
       map_one_left := fun x ↦ congrArg φ.1 (H.apply_one x)
       prop' := fun t ↦ (H.prop' t).comp φ hφ }⟩

theorem ConeClasses.map_mk (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B)
    (f : ConeMap s₀ A a₀) : ConeClasses.map s₀ φ hφ (.mk f) =
      .mk ⟨φ.1.toContinuousMap.comp f.1, f.2.comp φ hφ⟩ := rfl

end Relative

end TopComb
