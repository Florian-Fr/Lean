module

public import TopComb.TransformationGroups.TwistedTransport
public import TopComb.TransformationGroups.IntervalMesh
public import TopComb.TransformationGroups.TwistedTranslation

/-!
# Equivariant motion in a twisted bundle

A translation function defined near the fibre relation allows a point of a fibre to move
to a nearby fibre. Iterating this operation along a homotopy with a continuous invariant mesh
gives an equivariant map to the final fibre. The number of steps need only be locally bounded.
-/

@[expose] public section

noncomputable section

open Set Function Filter Topology unitInterval

namespace TopComb

variable {Γ G X B : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [MulAction Γ X] [MulAction Γ B]
  {α : Γ →* MulAut G} {p : X → B}

/-- A continuous way to send a point of one fibre to any nearby fibre, equivariantly
for both group actions. Only values over the open neighborhood `dom` are used. -/
structure TwistedMotion (Γ G : Type*) [Group Γ] [Group G] [MulAction G X]
    [MulAction Γ X] [MulAction Γ B] (p : X → B) where
  dom : Set (B × B)
  isOpen : IsOpen dom
  diag : ∀ b, (b,b) ∈ dom
  move : B × X → X
  cont : ContinuousOn move {z | (z.1, p z.2) ∈ dom}
  proj : ∀ b x, p (move (b,x)) = b
  stay : ∀ x, move (p x, x) = x
  fiber : ∀ g b x, (b, p x) ∈ dom → move (b, (g : G) • x) = g • move (b,x)
  base : ∀ γ b x, (b, p x) ∈ dom → move ((γ : Γ) • b, γ • x) = γ • move (b,x)

namespace IsTwistedBundle

/-- The value of the translation at a point of the target fibre and the starting point,
acting on the former, is independent of the choice in the target fibre. -/
theorem motion_of_translation (h : IsTwistedBundle α p)
    (U : Set (X × X)) (τ : X × X → G) (ho : IsOpen U)
    (hd : ∀ x y, p x = p y → (x,y) ∈ U) (hc : ContinuousOn τ U)
    (he : ∀ x y, p x = p y → τ (x,y) • x = y)
    (hm : ∀ (g g' : G) (γ : Γ) x y, (x,y) ∈ U →
      (g • (γ • x), g' • (γ • y)) ∈ U ∧
        τ (g • (γ • x), g' • (γ • y)) = g' * α γ (τ (x,y)) * g⁻¹) :
    Nonempty (TwistedMotion Γ G p) := by
  have hGG (g g' : G) x y (hu : (x,y) ∈ U) :
      (g • x, g' • y) ∈ U ∧ τ (g • x, g' • y) = g' * τ (x,y) * g⁻¹ := by
    simpa using hm g g' 1 x y hu
  let W := Prod.map p p '' U
  have hU {x y} (hw : (p x,p y) ∈ W) : (x,y) ∈ U := by
    obtain ⟨⟨u,v⟩, huv, hxy⟩ := hw
    obtain ⟨g, rfl⟩ := h.principal.exists_smul_eq (show p u = p x from congrArg Prod.fst hxy)
    obtain ⟨g', rfl⟩ := h.principal.exists_smul_eq (show p v = p y from congrArg Prod.snd hxy)
    exact (hGG g g' u v huv).1
  let s := surjInv h.principal.surjective
  have hs : ∀ b, p (s b) = b := surjInv_eq h.principal.surjective
  let f : B × X → X := fun z => τ (s z.1, z.2) • s z.1
  have hf (x y) (hu : (x,y) ∈ U) : f (p x, y) = τ (x,y) • x := by
    obtain ⟨g, hg⟩ := h.principal.exists_smul_eq (hs (p x)).symm
    change τ (s (p x), y) • s (p x) = _
    rw [← hg]
    have heq := (hGG g 1 x y hu).2
    rw [one_smul, one_mul] at heq
    rw [heq, mul_smul, inv_smul_smul]
  have hV (b x) (hw : (b,p x) ∈ W) : (s b,x) ∈ U := hU (by rwa [hs])
  have := h.continuous_fiber
  refine ⟨W, (h.principal.isOpenMap.prodMap h.principal.isOpenMap) _ ho, ?_,
    f, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact ⟨(s b,s b), hd _ _ rfl, Prod.ext (hs b) (hs b)⟩
  · rintro ⟨b,x⟩ hw
    obtain ⟨y, rfl⟩ := h.principal.surjective b
    apply ContinuousAt.continuousWithinAt
    let q : X × X → B × X := Prod.map p id
    have hq : IsOpenMap q := h.principal.isOpenMap.prodMap IsOpenMap.id
    have hut := ho.mem_nhds (hU (x := y) (y := x) hw)
    have ht : ContinuousAt (f ∘ q) (y,x) :=
      ((hc.continuousAt hut).smul continuous_fst.continuousAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem hut fun z hz => hf z.1 z.2 hz)
    exact (tendsto_map'_iff.mpr ht).mono_left (hq.nhds_le (y,x))
  · intro b x
    exact (h.principal.proj_smul _ _).trans (hs b)
  · intro x
    rw [hf x x (hd x x rfl), he x x rfl]
  · intro g b x hw
    have heq := (hGG 1 g _ _ (hV b x hw)).2
    simp only [one_smul, inv_one, mul_one] at heq
    change τ (s b,g • x) • s b = g • τ (s b,x) • s b
    rw [heq, mul_smul]
  · intro γ b x hw
    have heq := hm 1 1 γ _ _ (hV b x hw)
    simp only [one_smul, inv_one, one_mul, mul_one] at heq
    have h₁ := hf _ _ heq.1
    rw [h.proj_smul, hs, heq.2] at h₁
    exact h₁.trans (h.twist γ _ _).symm

end IsTwistedBundle

namespace TwistedMotion

variable {Z : Type*} [TopologicalSpace Z] [MulAction Γ Z] [MulAction G Z]
  (m : TwistedMotion Γ G p)

omit [TopologicalSpace Γ] [TopologicalSpace G] in
/-- Follow a sequence of nearby fibres that is locally constant from some index on.
The times at which different paths stabilize may differ. -/
theorem follow (u : ℕ → Z → B) (hu : ∀ n, Continuous (u n))
    (hn : ∀ n z, (u (n + 1) z, u n z) ∈ m.dom)
    (hg : ∀ (g : G) n z, u n (g • z) = u n z)
    (hγ : ∀ (γ : Γ) n z, u n (γ • z) = γ • u n z)
    (v : Z → B) (hv : ∀ z, ∃ N, ∀ᶠ w in 𝓝 z, ∀ n ≥ N, u n w = v w)
    (f : C(Z, X)) (hp : ∀ z, p (f z) = u 0 z)
    (hf : ∀ (g : G) z, f (g • z) = g • f z) (hf' : ∀ (γ : Γ) z, f (γ • z) = γ • f z) :
    ∃ F : C(Z, X), (∀ z, p (F z) = v z) ∧ (∀ (g : G) z, F (g • z) = g • F z) ∧
      (∀ (γ : Γ) z, F (γ • z) = γ • F z) := by
  let F : ℕ → Z → X := Nat.rec (motive := fun _ => Z → X) f
    (fun n F z => m.move (u (n + 1) z, F z))
  have step (n : ℕ) (z : Z) : F (n + 1) z = m.move (u (n + 1) z, F n z) := rfl
  have hF (n : ℕ) (z : Z) : p (F n z) = u n z := by
    cases n with
    | zero => exact hp z
    | succ n => exact m.proj _ _
  have hmem (n : ℕ) (z : Z) : (u (n + 1) z, p (F n z)) ∈ m.dom := by
    rw [hF]; exact hn n z
  have hc : ∀ n, Continuous (F n) := by
    intro n
    induction n with
    | zero => exact f.continuous
    | succ n ih =>
      exact m.cont.comp_continuous ((hu (n+1)).prodMk ih) (hmem n)
  have hG (g : G) (n : ℕ) (z : Z) : F n (g • z) = g • F n z := by
    induction n with
    | zero => exact hf _ _
    | succ n ih => rw [step, step, hg, ih, m.fiber _ _ _ (hmem n z)]
  have hΓ (γ : Γ) (n : ℕ) (z : Z) : F n (γ • z) = γ • F n z := by
    induction n with
    | zero => exact hf' _ _
    | succ n ih => rw [step, step, hγ, ih, m.base _ _ _ (hmem n z)]
  have stable (z : Z) (N : ℕ) (hz : ∀ n ≥ N, u n z = v z) (n : ℕ) (hn : N ≤ n) :
      F n z = F N z := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [step, hz _ (by omega), ← hz _ hn, ← hF, m.stay, ih]
  choose N hN using hv
  let T := fun z => F (N z) z
  have eq (z : Z) (n : ℕ) (hn : N z ≤ n) : F n z = T z :=
    stable z _ (hN z).self_of_nhds n hn
  have cont : Continuous T := by
    refine continuous_iff_continuousAt.mpr fun z => (hc (N z)).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hN z] with w hw
    exact (eq w (max (N w) (N z)) (le_max_left ..)).symm.trans
      (stable w (N z) hw _ (le_max_right ..))
  refine ⟨⟨T, cont⟩, fun z => (hF (N z) z).trans ((hN z).self_of_nhds _ le_rfl), ?_, ?_⟩
  · intro g z
    let n := max (N (g • z)) (N z)
    exact (eq _ n (le_max_left ..)).symm.trans
      ((hG g n z).trans (congrArg (g • ·) (eq _ n (le_max_right ..))))
  · intro γ z
    let n := max (N (γ • z)) (N z)
    exact (eq _ n (le_max_left ..)).symm.trans
      ((hΓ γ n z).trans (congrArg (γ • ·) (eq _ n (le_max_right ..))))

variable {Y : Type*} [TopologicalSpace Y] [MulAction Γ Y]

include m in
omit [TopologicalSpace G] in
/-- Lift the end of an equivariant homotopy starting at a variable time. The starting
family is indexed by `Z`, with parameter map `b : Z → Y` and time `a : Z → I`. -/
theorem liftEnd [CompactSpace Γ] [TopologicalSpace.MetrizableSpace B] [ContinuousSMul Γ Y]
    (H : C(Y × I, B)) (hH : ∀ (γ : Γ) y t, H (γ • y, t) = γ • H (y, t))
    (b : C(Z, Y)) (a : C(Z, I)) (f : C(Z, X))
    (hb : ∀ (g : G) z, b (g • z) = b z) (hb' : ∀ (γ : Γ) z, b (γ • z) = γ • b z)
    (ha : ∀ (g : G) z, a (g • z) = a z) (ha' : ∀ (γ : Γ) z, a (γ • z) = a z)
    (hp : ∀ z, p (f z) = H (b z, a z))
    (hf : ∀ (g : G) z, f (g • z) = g • f z) (hf' : ∀ (γ : Γ) z, f (γ • z) = γ • f z) :
    ∃ F : C(Z, X), (∀ z, p (F z) = H (b z, 1)) ∧ (∀ (g : G) z, F (g • z) = g • F z) ∧
      (∀ (γ : Γ) z, F (γ • z) = γ • F z) := by
  -- The space of paths in the target is metrizable. The parameter space need not be.
  let := TopologicalSpace.metrizableSpaceMetric B
  let q : C(I,B) × I × I → B × B := fun z => (z.1 z.2.1, z.1 z.2.2)
  have hq : Continuous q := by unfold q; fun_prop
  obtain ⟨δ, hpos, hδ⟩ := (m.isOpen.preimage hq).exists_continuous_pos_forall_dist_le
    (fun c t => m.diag (c t))
  obtain ⟨ρ, hρ, hi, hle⟩ := exists_invariant_minorant (Γ := Γ) (δ.comp H.curry)
    (fun y => (hpos (H.curry y)).1)
  let t : ℕ → Z → I := fun n z =>
    ⟨min 1 ((a z : ℝ) + (n : ℝ) * ρ (b z)),
      le_min zero_le_one (add_nonneg (a z).2.1 (mul_nonneg (by positivity) (hρ _).le)),
      min_le_left ..⟩
  let u : ℕ → Z → B := fun n z => H (b z, t n z)
  apply m.follow u _ _ _ _ (fun z => H (b z, 1)) _ f _ hf hf'
  · intro n
    unfold u t
    fun_prop
  · intro n z
    refine hδ (H.curry (b z)) (t (n+1) z) (t n z) (le_trans ?_ (hle (b z)))
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [t, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hr := hρ (b z)
    rw [abs_le]
    simp only [min_def]
    constructor <;> split_ifs <;> linarith
  · intro g n z
    simp only [u, t, hb, ha]
  · intro γ n z
    simp only [u, t, hb', ha', hi, hH]
  · intro z
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρ (b z))
    have h₁ := (div_lt_iff₀ (hρ _)).mp hN
    refine ⟨N, ?_⟩
    have hc : Continuous (fun w => (N : ℝ) * ρ (b w)) := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h₁] with w hw
    intro n hn
    have hle := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ n by exact_mod_cast hn) (hρ (b w)).le
    have ht : t n w = 1 := by
      apply Subtype.ext
      change (1 : ℝ) < N * ρ (b w) at hw
      exact min_eq_left (by linarith [(a w).2.1])
    exact congrArg (fun s => H (b w, s)) ht
  · intro z
    have h0 : t 0 z = a z := Subtype.ext (by simp [t, min_eq_right (a z).2.2])
    simpa only [u, h0] using hp z

end TwistedMotion


namespace IsTwistedBundle

variable (h : IsTwistedBundle α p)
  [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] [CompactSpace G]

include h in
/-- A twisted bundle for compact Lie groups admits local motion when the total space
is Hausdorff and its square is normal. -/
theorem exists_motion [T2Space X] [NormalSpace (X × X)]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : Nonempty (TwistedMotion Γ G p) := by
  obtain ⟨U, τ, ho, hd, hc, he, hm⟩ := h.exists_translation_extension hΓ hG
  exact h.motion_of_translation U τ ho hd hc he hm

end IsTwistedBundle

end TopComb
