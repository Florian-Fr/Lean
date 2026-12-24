module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.CubeClasses

/-!
# Relative equivariant homotopy sets as relative homotopy groups of mapping spaces

Let `X` be a `G`-space and `A` an invariant subset which contains the base point. Let `M(X)` and
`M(A)` be the spaces of pointed `G`-maps from `S^V`. This module identifies the set of homotopy
classes of pointed `G`-maps `(I ∧ S^{n+V}, ∂I ∧ S^{n+V}) → (X, A)` with the relative homotopy group
`π_{n+1}(M(X), M(A))` (`TopComb.relCubeClassesEquiv`), and the maps between the sets of classes

* `TopComb.coneInclusion`: `[S, A]⁰_G → [S, X]⁰_G`, composition with the inclusion,
* `TopComb.coneBoundary`: `[I ∧ S, ∂I ∧ S; X, A]⁰_G → [S, A]⁰_G`, the restriction to `1 ∧ S`,
* `TopComb.coneOfSphere`: `[S^{(n+1)+V}, X]⁰_G → [I ∧ S^{n+V}, ∂I ∧ S^{n+V}; X, A]⁰_G`,
  composition with the quotient map `I ∧ S^{n+V} → S^{(n+1)+V}`,

with the maps of the exact homotopy sequence of the pair `(M(X), M(A))`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval TauCeti CategoryTheory
open scoped Topology.Homotopy

universe u v w

namespace TopComb

/-! ### The maps of the sequence -/

section Maps

variable {G : Type*} [Group G] {S : Type*} [TopologicalSpace S] [MulAction G S] {X Y : Type*}
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {s₀ : S}
  {A : SubMulAction G X} {a₀ : A} {B : SubMulAction G Y} {b₀ : B}

/-- The inclusion of an invariant subset as a pointed `G`-map. -/
def subInclusion (A : SubMulAction G X) (a₀ : A) : PointedEquivariantMap G A X a₀ a₀ :=
  ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩, rfl⟩

@[simp]
theorem subInclusion_apply (a : A) : (subInclusion A a₀).1 a = a := rfl

omit [TopologicalSpace X] in
theorem fixed_coe (ha₀ : ∀ g : G, g • a₀ = a₀) (g : G) : g • (a₀ : X) = a₀ :=
  congrArg Subtype.val (ha₀ g)

/-- The map `[S, A]⁰_G → [S, X]⁰_G` induced by the inclusion. -/
def coneInclusion (s₀ : S) (A : SubMulAction G X) (a₀ : A) :
    PointedEquivariantHomotopyClasses G S A s₀ a₀ → PointedEquivariantHomotopyClasses G S X s₀ a₀ :=
  pointedPostcomp (subInclusion A a₀)

/-- The restriction of a map of pairs `(I ∧ S, ∂I ∧ S) → (X, A)` to `1 ∧ S`. -/
def ConeMap.face (f : ConeMap s₀ A a₀) : PointedEquivariantMap G S A s₀ a₀ :=
  ⟨⟨⟨fun s ↦ ⟨f.1 (1, s), f.2.2.2.2 s⟩, by fun_prop⟩, fun g s ↦ Subtype.ext (f.2.1 g 1 s)⟩,
    Subtype.ext (f.2.2.2.1 1)⟩

@[simp]
theorem ConeMap.face_apply (f : ConeMap s₀ A a₀) (s : S) : (f.face.1 s : X) = f.1 (1, s) := rfl

/-- The map `∂ : [I ∧ S, ∂I ∧ S; X, A]⁰_G → [S, A]⁰_G`, the restriction to `1 ∧ S`. -/
def coneBoundary (s₀ : S) (A : SubMulAction G X) (a₀ : A) :
    ConeClasses s₀ A a₀ → PointedEquivariantHomotopyClasses G S A s₀ a₀ :=
  Quotient.map ConeMap.face fun _ _ ⟨H⟩ ↦
    ⟨⟨⟨⟨fun p ↦ ⟨H (p.1, (1, p.2)), (H.prop' p.1).2.2.2 p.2⟩,
        (H.continuous.comp (by fun_prop : Continuous fun p : I × S ↦ (p.1, ((1 : I), p.2)))
          ).subtype_mk _⟩,
      fun _ ↦ Subtype.ext (H.apply_zero _), fun _ ↦ Subtype.ext (H.apply_one _)⟩,
      fun t g s ↦ Subtype.ext ((H.prop' t).1 g 1 s)⟩,
      fun t ↦ Subtype.ext ((H.prop' t).2.2.1 1)⟩

theorem coneBoundary_mk (f : ConeMap s₀ A a₀) :
    coneBoundary s₀ A a₀ (.mk f) = .mk f.face := rfl

/-- The restriction of a pointed `G`-map of pairs `(X, A) → (Y, B)` to `A`. -/
def restrictSub (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    PointedEquivariantMap G A B a₀ b₀ :=
  ⟨⟨⟨fun a ↦ ⟨φ.1 a, hφ a a.2⟩, (φ.1.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun g a ↦ Subtype.ext (φ.1.map_smul g (a : X))⟩, Subtype.ext φ.2⟩

/-- The boundary map is natural. -/
theorem coneBoundary_map (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B)
    (c : ConeClasses s₀ A a₀) : coneBoundary s₀ B b₀ (ConeClasses.map s₀ φ hφ c) =
      pointedPostcomp (restrictSub φ hφ) (coneBoundary s₀ A a₀ c) := by
  induction c using Quotient.inductionOn with | h f => rfl

end Maps

section SphereMaps

variable {G : Type*} [Group G] {V : Type*} [TopologicalSpace V] [T2Space V]
  [LocallyCompactSpace V] [MulAction G V] {n : ℕ} {X Y : Type*} [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {A : SubMulAction G X} {a₀ : A}
  {B : SubMulAction G Y} {b₀ : B}

/-- The composite of a pointed `G`-map `S^{(n+1)+V} → X` with the quotient map
`I ∧ S^{n+V} → S^{(n+1)+V}`, as a map of pairs. -/
def coneOfSphereMap (f : PointedEquivariantMap G (AddSphere G V (n + 1)) X ∞ a₀) :
    ConeMap (∞ : AddSphere G V n) A a₀ :=
  ⟨⟨fun p ↦ f.1 (coneSphere G (σ p.1) p.2), f.1.continuous.comp (continuous_coneSphere.comp
      (by fun_prop : Continuous fun p : I × AddSphere G V n ↦ (σ p.1, p.2)))⟩,
    fun g t s ↦ (congrArg f.1 (coneSphere_smul g _ s)).trans (f.1.map_smul g _),
    fun s ↦ by simpa using f.2, fun t ↦ by simpa using f.2, fun s ↦ by
      have h : f.1 (coneSphere G (σ 1) s) = a₀ := by simpa using f.2
      exact (congrArg (· ∈ A) h).mpr a₀.2⟩

@[simp]
theorem coneOfSphereMap_apply (f : PointedEquivariantMap G (AddSphere G V (n + 1)) X ∞ a₀)
    (p : I × AddSphere G V n) :
    (coneOfSphereMap f).1 p = f.1 (coneSphere G (σ p.1) p.2) := rfl

variable (V n A a₀) in
/-- The map `[S^{(n+1)+V}, X]⁰_G → [I ∧ S^{n+V}, ∂I ∧ S^{n+V}; X, A]⁰_G` which is defined by the
quotient map `I ∧ S^{n+V} → S^{(n+1)+V}`. -/
def coneOfSphere : PointedEquivariantHomotopyClasses G (AddSphere G V (n + 1)) X ∞ a₀ →
    ConeClasses (∞ : AddSphere G V n) A a₀ :=
  Quotient.map coneOfSphereMap fun f f' ⟨K, hK⟩ ↦
    ⟨{ toFun := fun p ↦ K (p.1, coneSphere G (σ p.2.1) p.2.2)
       continuous_toFun := K.continuous.comp (continuous_fst.prodMk (continuous_coneSphere.comp
        (by fun_prop : Continuous fun p : I × (I × AddSphere G V n) ↦ (σ p.2.1, p.2.2))))
       map_zero_left := fun x ↦ K.apply_zero _
       map_one_left := fun x ↦ K.apply_one _
       prop' := fun t ↦ by
        have h0 : K (t, ∞) = a₀ := hK t
        refine ⟨fun g r s ↦ ?_, fun s ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
        · exact (congrArg (fun z ↦ K (t, z)) (coneSphere_smul g _ s)).trans (K.map_smul t g _)
        · change K (t, coneSphere G (σ 0) s) = a₀
          simpa using h0
        · change K (t, coneSphere G (σ r) ∞) = a₀
          simpa using h0
        · change K (t, coneSphere G (σ 1) s) ∈ A
          rw [symm_one, coneSphere_zero, h0]
          exact a₀.2 }⟩

theorem coneOfSphere_mk (f : PointedEquivariantMap G (AddSphere G V (n + 1)) X ∞ a₀) :
    coneOfSphere V n A a₀ (.mk f) = .mk (coneOfSphereMap f) := rfl

/-- The map from absolute to relative classes is natural. -/
theorem coneOfSphere_map (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B)
    (c : PointedEquivariantHomotopyClasses G (AddSphere G V (n + 1)) X ∞ a₀) :
    ConeClasses.map ∞ φ hφ (coneOfSphere V n A a₀ c) =
      coneOfSphere V n B b₀ (pointedPostcomp φ c) := by
  induction c using Quotient.inductionOn with | h f => rfl

end SphereMaps

/-! ### The pair of mapping spaces -/

section Pair

variable {G : Type v} [Group G] {V : Type w} [TopologicalSpace V] [T2Space V]
  [LocallyCompactSpace V] [MulAction G V] {n : ℕ} {N : Type*} {X Y : Type u} [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {A : SubMulAction G X} {a₀ : A}
  {B : SubMulAction G Y} {b₀ : B}

theorem isEmbedding_postcomp_subInclusion (S : Type w) [TopologicalSpace S] [MulAction G S]
    (s₀ : S) (A : SubMulAction G X) (a₀ : A) :
    IsEmbedding (BasedMapSpace.postcomp s₀ (subInclusion A a₀)) := by
  refine ⟨?_, fun f f' h ↦ BasedMapSpace.ext fun s ↦ Subtype.ext
    (congrArg (fun k : BasedMapSpace G s₀ (a₀ : X) ↦ k.1 s) h)⟩
  have h1 : IsInducing (fun f : BasedMapSpace G s₀ a₀ ↦
      (subInclusion A a₀).1.toContinuousMap.comp f.1) :=
    (ContinuousMap.isInducing_postcomp _ (IsInducing.subtypeVal (t := (A : Set X)))).comp
      (⟨rfl⟩ : IsInducing (Subtype.val : BasedMapSpace G s₀ a₀ → C(S, A)))
  exact IsInducing.of_comp (BasedMapSpace.postcomp s₀ (subInclusion A a₀)).continuous
    continuous_subtype_val h1

variable (V) in
/-- The pair `(M(X), M(A))` of the spaces of pointed `G`-maps from `S^V`. -/
def mapSpacePair (A : SubMulAction G X) (a₀ : A) (ha₀ : ∀ g : G, g • a₀ = a₀) :
    BasedTopPair.{max u w} where
  pair := TopPair.of (A := TopCat.of (BasedMapSpace G (∞ : OnePoint V) a₀))
    (X := TopCat.of (BasedMapSpace G (∞ : OnePoint V) (a₀ : X)))
    (TopCat.ofHom (BasedMapSpace.postcomp ∞ (subInclusion A a₀)))
    (isEmbedding_postcomp_subInclusion _ _ A a₀)
  basepoint := BasedMapSpace.base ∞ ha₀

/-- The relative cube in `(M(X), M(A))` which belongs to a map of pairs
`f : (I ∧ S^{n+V}, ∂I ∧ S^{n+V}) → (X, A)`: it sends `(t, x)` to the map `s ↦ f(1 - t, [x, s])`. -/
def toRelCubes (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀)
    (f : ConeMap (∞ : AddSphere G V n) A a₀) : RelGenLoop N (mapSpacePair V A a₀ ha₀) :=
  RelGenLoop.mk (BasedMapSpace.curry (T := I × (I^N))
      ⟨fun p ↦ f.1 (σ p.1.1, cubeSphere G (fun i ↦ p.1.2 (e.symm i)) p.2),
        f.1.continuous.comp ((continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_cubeSphere.comp (by fun_prop : Continuous fun p : (I × (I^N)) × OnePoint V ↦
            ((fun i ↦ p.1.2 (e.symm i) : Fin n → I), p.2))))⟩
      (fun x g s ↦ (congrArg (fun z ↦ f.1 (σ x.1, z)) (cubeSphere_smul g _ s)).trans
        (f.2.1 g _ _))
      fun x ↦ (congrArg (fun z ↦ f.1 (σ x.1, z)) (cubeSphere_infty _)).trans (f.2.2.2.1 _))
    (fun x ↦ ⟨toCubes e ha₀ f.face x, BasedMapSpace.ext fun s ↦ by
      change f.1 (1, _) = f.1 (σ 0, _)
      rw [symm_zero]⟩)
    fun t x h ↦ BasedMapSpace.ext fun s ↦ by
      change f.1 (σ t, cubeSphere G (fun i ↦ x (e.symm i)) s) = a₀
      rcases h with rfl | ⟨i, hi⟩
      · rw [symm_one]
        exact f.2.2.1 _
      · rw [cubeSphere_of_mem_boundary ⟨e i, by simpa using hi⟩]
        exact f.2.2.2.1 _

theorem toRelCubes_apply (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀)
    (f : ConeMap (∞ : AddSphere G V n) A a₀) (t : I) (x : I^N) (s : OnePoint V) :
    (toRelCubes e ha₀ f (t, x) : BasedMapSpace G (∞ : OnePoint V) (a₀ : X)).1 s =
      f.1 (σ t, cubeSphere G (fun i ↦ x (e.symm i)) s) :=
  congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) (a₀ : X) ↦ k.1 s)
    (RelGenLoop.mk_apply (X := mapSpacePair V A a₀ ha₀) _ _ _ (t, x))

theorem toRelCubes_homotopic (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀)
    {f f' : ConeMap (∞ : AddSphere G V n) A a₀}
    (h : f.1.HomotopicWith f'.1 (IsConeMap G ∞ A a₀)) :
    RelGenLoop.Homotopic (toRelCubes e ha₀ f) (toRelCubes e ha₀ f') := by
  obtain ⟨H⟩ := h
  let F : C(I × (I × (I^N)), BasedMapSpace G (∞ : OnePoint V) (a₀ : X)) :=
    BasedMapSpace.curry (T := I × (I × (I^N)))
      ⟨fun p ↦ H (p.1.1, (σ p.1.2.1, cubeSphere G (fun i ↦ p.1.2.2 (e.symm i)) p.2)),
        H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_symm.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_cubeSphere.comp
              (by fun_prop : Continuous fun p : (I × (I × (I^N))) × OnePoint V ↦
                ((fun i ↦ p.1.2.2 (e.symm i) : Fin n → I), p.2)))))⟩
      (fun x g s ↦ (congrArg (fun z ↦ H (x.1, (σ x.2.1, z))) (cubeSphere_smul g _ s)).trans
        ((H.prop' x.1).1 g _ _))
      fun x ↦ (congrArg (fun z ↦ H (x.1, (σ x.2.1, z))) (cubeSphere_infty _)).trans
        ((H.prop' x.1).2.2.1 _)
  refine RelGenLoop.homotopic_iff.2 ⟨{
    toContinuousMap := F
    map_zero_left := fun p ↦ BasedMapSpace.ext fun s ↦ (H.apply_zero _).trans
      (toRelCubes_apply e ha₀ f p.1 p.2 s).symm
    map_one_left := fun p ↦ BasedMapSpace.ext fun s ↦ (H.apply_one _).trans
      (toRelCubes_apply e ha₀ f' p.1 p.2 s).symm
    prop' := fun r ↦ ?_ }⟩
  have hr := H.prop' r
  let f'' : ConeMap (∞ : AddSphere G V n) A a₀ := ⟨⟨fun p ↦ H (r, p), by fun_prop⟩, hr⟩
  have h1 : ∀ p : I × (I^N), toRelCubes e ha₀ f'' p = F (r, p) := fun p ↦
    BasedMapSpace.ext fun s ↦ toRelCubes_apply e ha₀ f'' p.1 p.2 s
  refine RelGenLoop.mem_iff.2 ⟨fun x ↦ ?_, fun t x h ↦ ?_⟩
  · have h2 := RelGenLoop.apply_zero_mem_range (toRelCubes e ha₀ f'') x
    rw [h1] at h2
    exact h2
  · have h2 := (RelGenLoop.mem_iff.1 (toRelCubes e ha₀ f'').2).2 t x h
    exact (h1 (t, x)).symm.trans h2

/-- The map of pairs which belongs to a continuous family of relative cubes. -/
theorem exists_coneMap_family (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀) {T : Type*}
    [TopologicalSpace T] [LocallyCompactSpace T]
    (H : C(T × (I × (I^N)), BasedMapSpace G (∞ : OnePoint V) (a₀ : X)))
    (hH : ∀ r, ∃ p : RelGenLoop N (mapSpacePair V A a₀ ha₀), ∀ y, p y = H (r, y)) :
    ∃ F : C(T × (I × AddSphere G V n), X), (∀ r t x s, F (r, (t, cubeSphere G x s)) =
      (H (r, (σ t, fun i ↦ x (e i)))).1 s) ∧
        ∀ r, IsConeMap G ∞ A a₀ (F.comp ⟨fun p ↦ (r, p), by fun_prop⟩) := by
  have hb : ∀ r t x, t = 1 ∨ x ∈ Cube.boundary N → ∀ s, (H (r, (t, x))).1 s = a₀ :=
    fun r t x h s ↦ by
      obtain ⟨p, hp⟩ := hH r
      rw [← hp]
      exact congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) (a₀ : X) ↦ k.1 s)
        ((RelGenLoop.mem_iff.1 p.2).2 t x h)
  have hA : ∀ r x s, (H (r, (0, x))).1 s ∈ A := fun r x s ↦ by
    obtain ⟨p, hp⟩ := hH r
    obtain ⟨k, hk⟩ := RelGenLoop.apply_zero_mem_range p x
    rw [← hp, ← hk]
    exact (k.1 s).2
  obtain ⟨F, hF⟩ := exists_descend_cubeSphere (G := G) (T := T × I)
    ⟨fun p : (T × I) × ((Fin n → I) × OnePoint V) ↦
        (H (p.1.1, (σ p.1.2, fun i ↦ p.2.1 (e i)))).1 p.2.2,
      BasedMapSpace.continuous_eval (H.continuous.comp (by fun_prop :
        Continuous fun p : (T × I) × ((Fin n → I) × OnePoint V) ↦
          (p.1.1, (σ p.1.2, (fun i ↦ p.2.1 (e i) : I^N))))) (by fun_prop)⟩ (fun _ ↦ (a₀ : X))
    (fun r x ⟨i, hi⟩ s ↦ hb _ _ _ (.inr ⟨e.symm i, by simpa using hi⟩) s)
    fun r x ↦ (H _).2.2
  have hF' : ∀ r t x s, F ((r, t), cubeSphere G x s) = (H (r, (σ t, fun i ↦ x (e i)))).1 s :=
    fun r t ↦ hF (r, t)
  refine ⟨⟨fun p ↦ F ((p.1, p.2.1), p.2.2), by fun_prop⟩, hF', fun r ↦
    ⟨fun g t z ↦ ?_, fun z ↦ ?_, fun t ↦ ?_, fun z ↦ ?_⟩⟩
  · obtain ⟨x, s, rfl⟩ := exists_cubeSphere_eq z
    change F ((r, t), g • cubeSphere G x s) = g • F ((r, t), cubeSphere G x s)
    rw [← cubeSphere_smul, hF', hF']
    exact (H _).2.1 g s
  · obtain ⟨x, s, rfl⟩ := exists_cubeSphere_eq z
    refine (hF' r 0 x s).trans ?_
    rw [symm_zero]
    exact hb _ _ _ (.inl rfl) s
  · have := hF' r t (fun _ ↦ 0) ∞
    rw [cubeSphere_infty] at this
    exact this.trans (H _).2.2
  · obtain ⟨x, s, rfl⟩ := exists_cubeSphere_eq z
    change F ((r, 1), cubeSphere G x s) ∈ A
    rw [hF', symm_one]
    exact hA _ _ _

theorem homotopic_of_toRelCubes (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀)
    {f f' : ConeMap (∞ : AddSphere G V n) A a₀}
    (h : RelGenLoop.Homotopic (toRelCubes e ha₀ f) (toRelCubes e ha₀ f')) :
    f.1.HomotopicWith f'.1 (IsConeMap G ∞ A a₀) := by
  obtain ⟨H⟩ := RelGenLoop.homotopic_iff.1 h
  obtain ⟨F, hF, hFc⟩ := exists_coneMap_family e ha₀ H.toContinuousMap
    fun r ↦ ⟨⟨_, H.prop' r⟩, fun _ ↦ rfl⟩
  refine ⟨⟨⟨F, fun p ↦ ?_, fun p ↦ ?_⟩, hFc⟩⟩
  · obtain ⟨t, z⟩ := p
    obtain ⟨x, s, rfl⟩ := exists_cubeSphere_eq z
    refine (hF 0 t x s).trans ?_
    refine (congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) (a₀ : X) ↦ k.1 s)
      (H.apply_zero (σ t, fun i ↦ x (e i)))).trans ?_
    exact (toRelCubes_apply e ha₀ f _ _ s).trans (by simp)
  · obtain ⟨t, z⟩ := p
    obtain ⟨x, s, rfl⟩ := exists_cubeSphere_eq z
    refine (hF 1 t x s).trans ?_
    refine (congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) (a₀ : X) ↦ k.1 s)
      (H.apply_one (σ t, fun i ↦ x (e i)))).trans ?_
    exact (toRelCubes_apply e ha₀ f' _ _ s).trans (by simp)

theorem exists_toRelCubes_eq (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀)
    (p : RelGenLoop N (mapSpacePair V A a₀ ha₀)) :
    ∃ f : ConeMap (∞ : AddSphere G V n) A a₀, toRelCubes e ha₀ f = p := by
  obtain ⟨F, hF, hFc⟩ := exists_coneMap_family e ha₀ (T := Unit)
    ⟨fun q ↦ p q.2, (map_continuous p.1).comp continuous_snd⟩ fun _ ↦ ⟨p, fun _ ↦ rfl⟩
  refine ⟨⟨_, hFc ()⟩, RelGenLoop.ext fun y ↦ BasedMapSpace.ext fun s ↦ ?_⟩
  refine (toRelCubes_apply e ha₀ _ y.1 y.2 s).trans ((hF () _ _ s).trans ?_)
  change (p (σ (σ y.1), fun i ↦ y.2 (e.symm (e i))) :
    BasedMapSpace G (∞ : OnePoint V) (a₀ : X)).1 s = _
  simp

/-- **The homotopy classes of maps of pairs `(I ∧ S^{n+V}, ∂I ∧ S^{n+V}) → (X, A)` are the elements
of the relative homotopy group `π_{n+1}(M(X), M(A))`** of the spaces of pointed `G`-maps from
`S^V`. -/
def relCubeClassesEquiv (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀) :
    ConeClasses (∞ : AddSphere G V n) A a₀ ≃ RelHomotopyGroup N (mapSpacePair V A a₀ ha₀) :=
  Equiv.ofBijective
    (Quotient.lift (fun f ↦ RelHomotopyGroup.mk (toRelCubes e ha₀ f)) fun _ _ h ↦
      RelHomotopyGroup.mk_eq_mk.2 (toRelCubes_homotopic e ha₀ h)) <| by
    constructor
    · rintro ⟨f⟩ ⟨f'⟩ h
      exact Quotient.sound (homotopic_of_toRelCubes e ha₀ (RelHomotopyGroup.mk_eq_mk.1 h))
    · intro c
      obtain ⟨p, rfl⟩ := RelHomotopyGroup.mk_surjective c
      obtain ⟨f, rfl⟩ := exists_toRelCubes_eq e ha₀ p
      exact ⟨ConeClasses.mk f, rfl⟩

theorem relCubeClassesEquiv_mk (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀)
    (f : ConeMap (∞ : AddSphere G V n) A a₀) :
    relCubeClassesEquiv e ha₀ (.mk f) = RelHomotopyGroup.mk (toRelCubes e ha₀ f) := rfl

/-! ### Comparison of the maps -/

omit [TopologicalSpace Y] [MulAction G Y] in
/-- The bijection of `[S^{n+V}, X]⁰_G` with `π_n(M(X))` is natural in `X`. -/
theorem map_cubeClassesEquiv {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {x₀ : X} {y₀ : Y}
    (e : N ≃ Fin n) (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)
    (φ : PointedEquivariantMap G X Y x₀ y₀)
    (c : PointedEquivariantHomotopyClasses G (AddSphere G V n) X ∞ x₀) :
    HomotopyGroup.map (BasedMapSpace.postcomp ∞ φ) (BasedMapSpace.postcomp_base hx₀ hy₀ φ)
      (cubeClassesEquiv e hx₀ c) = cubeClassesEquiv e hy₀ (pointedPostcomp φ c) := by
  induction c using Quotient.inductionOn with | h f => ?_
  exact (HomotopyGroup.map_mk _ _ _).trans (congrArg _ (GenLoop.ext _ _ fun _ ↦
    GenLoop.map_apply _ _ _ _))

/-- The restriction to `1 ∧ S^{n+V}` is the boundary map of the pair `(M(X), M(A))`. -/
theorem boundary_relCubeClassesEquiv (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀)
    (c : ConeClasses (∞ : AddSphere G V n) A a₀) :
    RelHomotopyGroup.boundary (relCubeClassesEquiv e ha₀ c) =
      cubeClassesEquiv e ha₀ (coneBoundary ∞ A a₀ c) := by
  induction c using Quotient.inductionOn with | h f => ?_
  change RelHomotopyGroup.boundary (RelHomotopyGroup.mk (toRelCubes e ha₀ f)) =
    ⟦toCubes e ha₀ f.face⟧
  rw [RelHomotopyGroup.boundary_mk]
  refine congrArg _ (GenLoop.ext _ _ fun x ↦ ?_)
  refine (RelGenLoop.boundary_apply_eq_iff _ _ _).2 (BasedMapSpace.ext fun s ↦ ?_)
  refine (toRelCubes_apply e ha₀ f 0 x s).trans ?_
  rw [symm_zero]
  rfl

/-- Composition with `I ∧ S^{n+V} → S^{(n+1)+V}` is the map from the absolute to the relative
homotopy group of the pair `(M(X), M(A))`. -/
theorem relCubeClassesEquiv_coneOfSphere (ha₀ : ∀ g : G, g • a₀ = a₀)
    (c : PointedEquivariantHomotopyClasses G (AddSphere G V (n + 1)) X ∞ a₀) :
    relCubeClassesEquiv (Equiv.refl (Fin n)) ha₀ (coneOfSphere V n A a₀ c) =
      RelHomotopyGroup.ofHomotopyGroup (X := mapSpacePair V A a₀ ha₀)
        (cubeClassesEquiv (finSuccEquiv n).symm (fixed_coe ha₀) c) := by
  induction c using Quotient.inductionOn with | h f => ?_
  change RelHomotopyGroup.mk (toRelCubes (Equiv.refl (Fin n)) ha₀ (coneOfSphereMap f)) =
    RelHomotopyGroup.ofHomotopyGroup (X := mapSpacePair V A a₀ ha₀)
      ⟦toCubes (finSuccEquiv n).symm (fixed_coe ha₀) f⟧
  refine Eq.trans ?_ (RelHomotopyGroup.ofHomotopyGroup_mk (X := mapSpacePair V A a₀ ha₀) _).symm
  refine congrArg _ (RelGenLoop.ext fun y ↦ BasedMapSpace.ext fun s ↦ ?_)
  refine (toRelCubes_apply _ ha₀ _ y.1 y.2 s).trans ?_
  refine Eq.trans ?_ (congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) (a₀ : X) ↦ k.1 s)
    (RelGenLoop.ofGenLoop_apply (X := mapSpacePair V A a₀ ha₀) _ y)).symm
  change f.1 (coneSphere G (σ (σ y.1)) (cubeSphere G y.2 s)) = f.1 (cubeSphere G _ s)
  rw [symm_symm, coneSphere_cubeSphere]
  refine congrArg f.1 (congrArg (cubeSphere G · s) (funext fun i ↦ ?_))
  have h0 := piOptionEquivProdHomeomorph_symm_apply_none (fun _ : Option (Fin n) ↦ I) y
  have h1 := piOptionEquivProdHomeomorph_symm_apply_some (fun _ : Option (Fin n) ↦ I) y
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact h0.symm
  · exact (h1 i).symm

/-- The map of pairs `(M(X), M(A)) → (M(Y), M(B))` which is induced by a pointed `G`-map of
pairs. -/
def mapSpacePairMap (ha₀ : ∀ g : G, g • a₀ = a₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
    (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    mapSpacePair V A a₀ ha₀ ⟶ mapSpacePair V B b₀ hb₀ where
  toTopPairHom := TopPair.ofHom (TopCat.ofHom (BasedMapSpace.postcomp ∞ φ))
    (TopCat.ofHom (BasedMapSpace.postcomp ∞ (restrictSub φ hφ))) rfl
  map_basepoint := BasedMapSpace.postcomp_base ha₀ hb₀ _

/-- The bijection of the relative classes with the relative homotopy group is natural. -/
theorem map_relCubeClassesEquiv (e : N ≃ Fin n) (ha₀ : ∀ g : G, g • a₀ = a₀)
    (hb₀ : ∀ g : G, g • b₀ = b₀) (φ : PointedEquivariantMap G X Y a₀ b₀)
    (hφ : ∀ a ∈ A, φ.1 a ∈ B) (c : ConeClasses (∞ : AddSphere G V n) A a₀) :
    RelHomotopyGroup.map (mapSpacePairMap ha₀ hb₀ φ hφ) (relCubeClassesEquiv e ha₀ c) =
      relCubeClassesEquiv e hb₀ (ConeClasses.map ∞ φ hφ c) := by
  induction c using Quotient.inductionOn with | h f => ?_
  change RelHomotopyGroup.map _ (RelHomotopyGroup.mk (toRelCubes e ha₀ f)) =
    RelHomotopyGroup.mk (toRelCubes e hb₀ ⟨φ.1.toContinuousMap.comp f.1, f.2.comp φ hφ⟩)
  rw [RelHomotopyGroup.map_mk]
  refine congrArg _ (RelGenLoop.ext fun y ↦ BasedMapSpace.ext fun s ↦ ?_)
  refine (congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) (b₀ : Y) ↦ k.1 s)
    (RelGenLoop.map_apply (mapSpacePairMap ha₀ hb₀ φ hφ) _ y)).trans ?_
  refine Eq.trans ?_ (toRelCubes_apply e hb₀ _ y.1 y.2 s).symm
  exact congrArg φ.1 (toRelCubes_apply e ha₀ f y.1 y.2 s)

end Pair

end TopComb
