module

public import TopComb.BorelCech.CircleProjectiveReduction

/-!
# Equivariant classes at the fixed points of a group of prime order

Let `G` be a group of prime order `p` and `X` a `G`-space. A fixed point `x` gives the homomorphism
`CechBorel.fixedAt x : Ȟ_G^*(X; ℤ_p) → Ȟ_G^*(pt; ℤ_p)`.

* `CechBorel.fixedAt_eq_of_isPreconnected`: the values of a class at the points of a connected set
  of fixed points agree.
* `CechBorel.mem_of_fixedAt_eq`: let `X` be finitistic, let `1, a, …, aʰ` be a basis of
  `Ȟ^*(X; ℤ_p)` and let `α ∈ Ȟ_Gⁿ(X; ℤ_p)` restrict to `a`. If the values of `α` at the fixed points
  `x` and `y` agree, then every open and closed subset of the fixed set that contains `x` contains
  `y`.

These are the two directions of Proposition VII.5.3 of Bredon, *Introduction to Compact
Transformation Groups*, p. 395, for the group `ℤ_p`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory DirectSum TopComb.Smith

namespace TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

section Naturality

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- The map of the homomorphism `G → 1` for a trivial action. -/
def trivialPull (hX : ∀ (g : G) (x : X), g • x = x) (n : ℕ) :
    cohomology (G := PUnit.{1}) (∅ : Set X) (trivialCoeff PUnit.{1} (Fp.{0} p)) n →ₗ[ZMod p]
      BorelGroup p G X n :=
  (cohomologyInMap (1 : G →* PUnit.{1}) (f := (id : X → X)) continuous_id (fun g x => hX g x)
    subset_rfl subset_rfl
      (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) (LinearMap.id : Fp.{0} p →ₗ[ZMod p] Fp.{0} p))
        n).hom

theorem fromBase_eq_trivialPull (hX : ∀ (g : G) (x : X), g • x = x) (n : ℕ)
    (x : Cech.CohomologyGroup (ZMod p) X n) : (fromBase p (∅ : Set X) hX n).hom x =
      trivialPull hX n ((trivialGroupIso (∅ : Set X) (Fp.{0} p) n).inv.hom x) :=
  rfl

/-- The map of the cohomology for the trivial group. -/
def trivialGroupMap {f : X → Y} (hf : Continuous f) (n : ℕ) :
    cohomology (G := PUnit.{1}) (∅ : Set Y) (trivialCoeff PUnit.{1} (Fp.{0} p)) n →ₗ[ZMod p]
      cohomology (G := PUnit.{1}) (∅ : Set X) (trivialCoeff PUnit.{1} (Fp.{0} p)) n :=
  (cohomologyInMap (MonoidHom.id PUnit.{1}) hf (fun _ _ => rfl) (subset_univ _)
    (empty_subset (f ⁻¹' ∅)) (CoeffHom.id (trivialCoeff PUnit.{1} (Fp.{0} p))) n).hom

theorem trivialGroupMap_inv {f : X → Y} (hf : Continuous f) {n : ℕ}
    (y : Cech.CohomologyGroup (ZMod p) Y n) :
    trivialGroupMap hf n ((trivialGroupIso (∅ : Set Y) (Fp.{0} p) n).inv.hom y) =
      (trivialGroupIso (∅ : Set X) (Fp.{0} p) n).inv.hom (Cech.groupMap hf n y) := by
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (trivialGroupIso_naturality (M := Fp.{0} p) hf (empty_subset (f ⁻¹' ∅)) n))
      ((trivialGroupIso (∅ : Set Y) (Fp.{0} p) n).inv.hom y)
  have h₂ : (trivialGroupIso (∅ : Set X) (Fp.{0} p) n).hom.hom
      (trivialGroupMap hf n ((trivialGroupIso (∅ : Set Y) (Fp.{0} p) n).inv.hom y)) =
        Cech.groupMap hf n y :=
    h₁.trans (congrArg (Cech.groupMap hf n) (trivialGroupIso_hom_inv y))
  rw [← h₂, trivialGroupIso_inv_hom]

theorem borelGroupMap_trivialPull (hX : ∀ (g : G) (x : X), g • x = x)
    (hY : ∀ (g : G) (y : Y), g • y = y) {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) {n : ℕ}
    (y : cohomology (G := PUnit.{1}) (∅ : Set Y) (trivialCoeff PUnit.{1} (Fp.{0} p)) n) :
    borelGroupMap hf hfe n (trivialPull hY n y) = trivialPull hX n (trivialGroupMap hf n y) := by
  have h : ∀ (c : G) x, f (c • x) = (1 : G →* PUnit.{1}) c • f x := fun c x =>
    congrArg f (hX c x)
  have h₁ := BorelCech.cohomologyInMap_cohomologyInMap (α := MonoidHom.id G)
    (β := (1 : G →* PUnit.{1})) (γ := (1 : G →* PUnit.{1})) (f := f) (g := (id : Y → Y)) (h := f)
    rfl rfl hf hfe continuous_id (fun g y => hY g y) hf h (subset_univ univ)
    (empty_subset (f ⁻¹' ∅)) subset_rfl subset_rfl (subset_univ _) (empty_subset (f ⁻¹' ∅))
    (CoeffHom.id (trivialCoeff G (Fp.{0} p)))
    (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) (LinearMap.id : Fp.{0} p →ₗ[ZMod p] Fp.{0} p))
    (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) (LinearMap.id : Fp.{0} p →ₗ[ZMod p] Fp.{0} p)) rfl y
  have h₂ := BorelCech.cohomologyInMap_cohomologyInMap (α := (1 : G →* PUnit.{1}))
    (β := MonoidHom.id PUnit.{1}) (γ := (1 : G →* PUnit.{1})) (f := (id : X → X)) (g := f)
    (h := f) (A' := univ) rfl rfl continuous_id (fun g x => hX g x) hf (fun _ _ => rfl) hf
    h subset_rfl
    subset_rfl (subset_univ _) (empty_subset (f ⁻¹' ∅)) (subset_univ _) (empty_subset (f ⁻¹' ∅))
    (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) (LinearMap.id : Fp.{0} p →ₗ[ZMod p] Fp.{0} p))
    (CoeffHom.id (trivialCoeff PUnit.{1} (Fp.{0} p)))
    (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) (LinearMap.id : Fp.{0} p →ₗ[ZMod p] Fp.{0} p)) rfl y
  exact h₁.trans h₂.symm

/-- **The pullback along the projection is natural** for maps of spaces with trivial action. -/
theorem borelGroupMap_fromBase (hX : ∀ (g : G) (x : X), g • x = x)
    (hY : ∀ (g : G) (y : Y), g • y = y) {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) {n : ℕ} (y : Cech.CohomologyGroup (ZMod p) Y n) :
    borelGroupMap hf hfe n ((fromBase p (∅ : Set Y) hY n).hom y) =
      (fromBase p (∅ : Set X) hX n).hom (Cech.groupMap hf n y) := by
  rw [fromBase_eq_trivialPull, borelGroupMap_trivialPull hX hY, trivialGroupMap_inv,
    ← fromBase_eq_trivialPull]

/-- The naturality of the pullback along the projection, in the cohomology rings. -/
theorem borelRingMap_baseRingMap (hX : ∀ (g : G) (x : X), g • x = x)
    (hY : ∀ (g : G) (y : Y), g • y = y) {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) (y : Cech.CohomologyRing (ZMod p) Y) :
    borelRingMap hf hfe (baseRingMap hY y) = baseRingMap hX (Cech.cohomologyRingMap hf y) := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n y =>
    rw [baseRingMap_of, borelRingMap_of, borelGroupMap_fromBase hX hY, Cech.cohomologyRingMap_of,
      baseRingMap_of]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Naturality

variable {X : Type} [TopologicalSpace X] [MulAction G X]

variable (p) in
/-- **The value at a fixed point** `x`: the homomorphism `Ȟ_G^*(X; ℤ_p) → Ȟ_G^*(pt; ℤ_p)`. -/
def fixedAt (x : X) (hx : ∀ g : G, g • x = x) : BorelRing p G X →ₐ[ZMod p] BorelRing p G PUnit :=
  borelRingMap (f := fun _ : PUnit => x) continuous_const fun g _ => (hx g).symm

/-- Composites of the ring maps, with the composite given pointwise. -/
theorem borelRingMap_borelRingMap {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z] {f : X → Y} {g : Y → Z}
    {l : X → Z} (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x) (hg : Continuous g)
    (hge : ∀ (c : G) x, g (c • x) = c • g x) (hl : Continuous l)
    (hle : ∀ (c : G) x, l (c • x) = c • l x) (h : ∀ x, g (f x) = l x) (z : BorelRing p G Z) :
    borelRingMap hf hfe (borelRingMap hg hge z) = borelRingMap hl hle z := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n z =>
    rw [borelRingMap_of, borelRingMap_of, borelRingMap_of]
    exact congrArg _ (BorelCech.cohomologyInMap_cohomologyInMap (γ := MonoidHom.id G)
      (h := l) rfl (funext h) hf hfe hg hge hl hle (subset_univ _) (empty_subset _)
        (subset_univ _) (empty_subset _) (subset_univ _) (empty_subset _) (CoeffHom.id _)
        (CoeffHom.id _) (CoeffHom.id _) rfl z)
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The value at the image of a point. -/
theorem fixedAt_borelRingMap {Y : Type} [TopologicalSpace Y] [MulAction G Y] {f : X → Y}
    (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x) (x : X)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • f x = f x) (z : BorelRing p G Y) :
    fixedAt p x hx (borelRingMap hf hfe z) = fixedAt p (f x) hy z :=
  borelRingMap_borelRingMap _ _ hf hfe _ _ (fun _ => rfl) z

/-- **The values of a class at the points of a connected space with trivial action agree.** -/
theorem fixedAt_eq_of_connectedSpace [T2Space X] [ConnectedSpace X] (hG : Nat.card G = p)
    (hX : ∀ (g : G) (x : X), g • x = x) (z : BorelRing p G X) (x y : X) :
    fixedAt p x (hX · x) z = fixedAt p y (hX · y) z := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{0} p hG
  induction z using borelRing_induction W hX (hG := hG) with
  | h0 => rw [map_zero, map_zero]
  | hadd u v hu hv => rw [map_add, map_add, hu, hv]
  | h a i u =>
    rw [map_mul, map_mul, fixedAt, fixedAt, borelRingMap_pull, borelRingMap_pull,
      borelRingMap_baseRingMap (fun _ _ => rfl) hX, borelRingMap_baseRingMap (fun _ _ => rfl) hX,
      Cech.cohomologyRingMap_of, Cech.cohomologyRingMap_of]
    congr 3
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain ⟨r, rfl⟩ := Cech.exists_smul_one_eq_of_connectedSpace u
      rw [map_smul, map_smul, Cech.groupMap_one, Cech.groupMap_one]
    · have := Cech.subsingleton_cohomologyGroup_point.{0} (ZMod p) hi.ne'
      exact Subsingleton.elim _ _

/-- **The values of a class at the points of a connected set of fixed points agree.** -/
theorem fixedAt_eq_of_isPreconnected [T2Space X] (hG : Nat.card G = p) {K : Set X}
    (hK : IsPreconnected K) (hKF : ∀ x ∈ K, ∀ g : G, g • x = x) (z : BorelRing p G X) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : fixedAt p x (hKF x hx) z = fixedAt p y (hKF y hy) z := by
  let S : SubMulAction G X := ⟨K, fun g {x} hx => by rwa [hKF x hx g]⟩
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 ⟨⟨x, hx⟩, hK⟩
  have hS : ∀ (g : G) (s : S), g • s = s := fun g s => Subtype.ext (hKF s s.2 g)
  have h := fixedAt_eq_of_connectedSpace hG hS (borelRingMap (f := (Subtype.val : S → X))
    continuous_subtype_val (fun _ _ => rfl) z) ⟨x, hx⟩ ⟨y, hy⟩
  rwa [fixedAt_borelRingMap continuous_subtype_val (fun _ _ => rfl) (⟨x, hx⟩ : S) _ (hKF x hx),
    fixedAt_borelRingMap continuous_subtype_val (fun _ _ => rfl) (⟨y, hy⟩ : S) _ (hKF y hy)] at h

/-- The classes `w_a` of a point are not zero. -/
theorem pull_point_ne_zero (W : ClassifyingGenerators.{0} p G) (hG : Nat.card G = p) (a : ℕ) :
    W.pull PUnit a ≠ 0 := fun h => by
  have h₁ := dehomogenize_pull W hG (F := PUnit) (fun _ _ => rfl) a
  rw [h, map_zero] at h₁
  exact Cech.one_ne_zero_of_nonempty (k := ZMod p) (Y := PUnit)
    (DirectSum.of_injective 0 (h₁.symm.trans (map_zero _).symm))

/-- The classes of a point are the multiples of the classes `w_n`. -/
theorem exists_smul_pull_point (W : ClassifyingGenerators.{0} p G) (hG : Nat.card G = p) {n : ℕ}
    (z : BorelGroup p G PUnit n) : ∃ u : ZMod p,
      of (BorelGroup p G PUnit) n z = u • W.pull _ n := by
  obtain ⟨y, rfl⟩ := (trivialEquiv W hG (F := PUnit) (fun _ _ => rfl) ∅ n).surjective z
  obtain ⟨u, hu⟩ := Cech.exists_smul_one_eq_of_connectedSpace (k := ZMod p) (y 0)
  refine ⟨u, ?_⟩
  rw [of_trivialEquiv, Finset.sum_eq_single 0 (fun i _ hi => ?_)
    fun h => absurd (Finset.mem_univ _) h, ← hu]
  · change W.pull PUnit (n - 0) * baseRingMap _ (DirectSum.lof (ZMod p) ℕ
      (Cech.CohomologyGroup (ZMod p) PUnit) 0 (u • Cech.one PUnit.{1} PUnit (ZMod p))) = _
    rw [map_smul, map_smul, DirectSum.lof_eq_of, Cech.of_one, map_one, mul_smul_comm, mul_one,
      Nat.sub_zero]
  · have := Cech.subsingleton_cohomologyGroup_point.{0} (ZMod p)
      (n := (i : ℕ)) fun h => hi (Fin.ext h)
    rw [Subsingleton.elim (y i) 0, map_zero, map_zero, mul_zero]

/-- An open and closed set `U` has a class of degree `0` with the value `1` at the points of `U` and
the value `0` at the other points. -/
theorem exists_class_of_isClopen {k : Type} [Field k] {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ParacompactSpace Y] {U : Set Y} (hU : IsClopen U) {x y : Y} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e : Cech.CohomologyGroup k Y 0,
      Cech.groupMap (continuous_const : Continuous fun _ : PUnit => x) 0 e =
        Cech.one PUnit.{1} PUnit k ∧
      Cech.groupMap (continuous_const : Continuous fun _ : PUnit => y) 0 e = 0 := by
  obtain ⟨e, he⟩ := (Cech.bijective_mvToProd_of_disjoint (X := Y) (A := ∅) isClosed_empty
    hU.isClosed hU.compl.isClosed (union_compl_self U) (Smith.fieldCoeff.{0, 0} k)
    (inter_compl_self U) 0).2 (Cech.one PUnit.{1} U k, 0)
  have h1 : Cech.groupMap (continuous_subtype_val : Continuous (Subtype.val : U → Y)) 0 e =
      Cech.one PUnit.{1} U k := congrArg Prod.fst he
  have h2 : Cech.groupMap (continuous_subtype_val : Continuous (Subtype.val : ↥Uᶜ → Y)) 0 e = 0 :=
    congrArg Prod.snd he
  refine ⟨e, ?_, ?_⟩
  · rw [Cech.groupMap_const_of_mem hx, h1, Cech.groupMap_one]
  · rw [Cech.groupMap_const_of_mem (show y ∈ Uᶜ from hy), h2, map_zero]

/-- **Classes that generate the fibre separate the components of the fixed set**: let `X` be
finitistic, let `1, a, …, aʰ` be a basis of `Ȟ^*(X; ℤ_p)` and let `α ∈ Ȟ_Gⁿ(X; ℤ_p)` restrict to
`a`. If the values of `α` at the fixed points `x` and `y` agree, every open and closed subset of the
fixed set that contains `x` contains `y`. -/
theorem mem_of_fixedAt_eq [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]
    (hG : Nat.card G = p) (hX : Cech.Finitistic X) {h n : ℕ} {a : Cech.CohomologyGroup (ZMod p) X n}
    (ha : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
      ∑ j, c j • of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ))
    {α : BorelGroup p G X n} (hα : (toCech (G := G) (∅ : Set X) (Fp.{0} p) n).hom α = a)
    {x y : X} (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
    (hxy : fixedAt p x hx (of (BorelGroup p G X) n α) = fixedAt p y hy (of (BorelGroup p G X) n α))
    {U : Set (fixedSub G X)} (hU : IsClopen U) (hxU : (⟨x, hx⟩ : fixedSub G X) ∈ U) :
    (⟨y, hy⟩ : fixedSub G X) ∈ U := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{0} p hG
  by_contra hyU
  have hm : ∀ i > h * n, Subsingleton (Cech.CohomologyGroup (ZMod p) X i) := fun i hi =>
    subsingleton_of_bijective_powers ha fun j hj hij => by
      have := Nat.mul_le_mul_right n hj
      omega
  have hF : ParacompactSpace (fixedSub G X) :=
    (TauCeti.isClosed_fixedPoints_of_continuousConstSMul :
      IsClosed (MulAction.fixedPoints G X)).isClosedEmbedding_subtypeVal.paracompactSpace
  let N := h * n + 1
  -- the two values agree on all classes of degree `N`
  have h₁ : ∀ z : BorelGroup p G X N, fixedAt p x hx (of (BorelGroup p G X) N z) =
      fixedAt p y hy (of (BorelGroup p G X) N z) := by
    intro z
    obtain ⟨Φ, hΦ⟩ := exists_basis_powers W hG ha hα (Nat.le_succ (h * n))
    obtain ⟨c, rfl⟩ := Φ.surjective z
    rw [hΦ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_mul, map_mul, map_pow, map_pow, hxy, fixedAt, fixedAt,
      borelRingMap_pull, borelRingMap_pull]
  -- a class of the fixed set with the values `w_N` and `0`
  obtain ⟨e, ex, ey⟩ := exists_class_of_isClopen (k := ZMod p) hU hxU hyU
  have hFt : ∀ (g : G) (s : fixedSub G X), g • s = s := fixedSub_smul
  obtain ⟨z', hz'⟩ : ∃ z', of (BorelGroup p G (fixedSub G X)) N z' =
      W.pull _ N * baseRingMap hFt (of (Cech.CohomologyGroup (ZMod p) _) 0 e) := by
    rw [baseRingMap_of]
    exact ⟨_, (borelOf_mul_of_eq (add_zero N) _ _).symm⟩
  obtain ⟨z, rfl⟩ := (bijective_borelGroupMap_fixed hG hX hm (Nat.lt_succ_self (h * n))).2 z'
  have h₂ : ∀ s : fixedSub G X, fixedAt p (s : X) s.2 (of (BorelGroup p G X) N z) =
      W.pull PUnit N * baseRingMap (fun _ _ => rfl) (of (Cech.CohomologyGroup (ZMod p) _) 0
        (Cech.groupMap (continuous_const : Continuous fun _ : PUnit => s) 0 e)) := by
    intro s
    rw [← fixedAt_borelRingMap (f := (Subtype.val : fixedSub G X → X)) continuous_subtype_val
      (fun _ _ => rfl) s (hFt · s) s.2, borelRingMap_of, hz', map_mul, fixedAt, borelRingMap_pull,
      borelRingMap_baseRingMap (fun _ _ => rfl) hFt, Cech.cohomologyRingMap_of]
  have h₃ := (h₂ ⟨x, hx⟩).symm.trans ((h₁ z).trans (h₂ ⟨y, hy⟩))
  rw [ex, ey, Cech.of_one, map_one, mul_one, map_zero, map_zero, mul_zero] at h₃
  exact pull_point_ne_zero W hG N h₃

end TopComb.CechBorel
