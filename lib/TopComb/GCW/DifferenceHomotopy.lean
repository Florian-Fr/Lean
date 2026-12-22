module

public import TopComb.GCW.DifferenceTransport

/-!
# Difference cochains for arbitrary equivariant homotopies

For a homotopy `k` on the lower skeleton, extend `k` starting at the first map and
compare its endpoint with the second map by the relative chain difference. Simultaneous
transport shows that the answer is independent of the extension. This gives the
concatenation, reversal, and coboundary identities in tom Dieck, *Transformation Groups*,
II(3.13)–(3.14), with coefficients in `Hₙ(Y; R)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

universe u

namespace TopComb.RelGCWComplex.SkeletonGMap

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{u, u} G C D} {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
  {n : ℕ} {a b c d : SkeletonGMap K (Y := Y) n}

/-- The restriction to the lower skeleton, including the case `n = 0` with domain `D`. -/
def below (a : SkeletonGMap K (Y := Y) n) : C(K.skeletonLT n, Y) :=
  a.toFun.comp ⟨Set.inclusion (K.skeletonLT_subset_succ n), continuous_inclusion _⟩

/-- A specified equivariant homotopy between the restrictions to `Xₙ₋₁`. -/
structure BelowHomotopy (a b : SkeletonGMap K (Y := Y) n) where
  homotopy : a.below.Homotopy b.below
  map_smul : ∀ (γ : G) (t : I) (x : K.skeletonLT n),
    homotopy (t, ⟨γ • x.1, K.smul_mem_skeletonLT γ x.2⟩) = γ • homotopy (t, x)

namespace BelowHomotopy

/-- Constant homotopy for maps agreeing on the lower skeleton. -/
def constant (e : a.EqOnBelow b) : a.BelowHomotopy b where
  homotopy := {
    toFun := fun z ↦ a.below z.2
    continuous_toFun := a.below.continuous.comp continuous_snd
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun x ↦ e x.1 x.2 }
  map_smul γ _ x := a.map_smul γ ⟨x.1, K.skeletonLT_subset_succ n x.2⟩

/-- Reverse the parameter of a homotopy. -/
def symm (k : a.BelowHomotopy b) : b.BelowHomotopy a where
  homotopy := k.homotopy.symm
  map_smul γ t x := k.map_smul γ (unitInterval.symm t) x

/-- Concatenation of homotopies. -/
def trans (k : a.BelowHomotopy b) (l : b.BelowHomotopy c) : a.BelowHomotopy c where
  homotopy := k.homotopy.trans l.homotopy
  map_smul γ t x := by
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [k.map_smul γ _ x, l.map_smul γ _ x]

/-- An extension of `k` over the next dimension, with prescribed endpoints. -/
def Extends (k : a.BelowHomotopy b) {f g : C(K.skeletonLT (n + 1), Y)} (F : f.Homotopy g) : Prop :=
  ∀ (t : I) (x : K.skeletonLT n),
    F (t, ⟨x.1, K.skeletonLT_subset_succ n x.2⟩) = k.homotopy (t, x)

variable [ContinuousSMul G Y]

omit [DiscreteTopology G] [T2Space X] in
/-- Equivariant homotopy extension with the entire prescribed homotopy retained.
One can start at any `c` which agrees with `a` on the lower skeleton. -/
theorem exists_lift (k : a.BelowHomotopy b) (e : c.EqOnBelow a) :
    ∃ d : SkeletonGMap K (Y := Y) n, d.EqOnBelow b ∧
      ∃ F : c.toFun.Homotopy d.toFun, k.Extends F ∧
        ∀ (γ : G) (t : I) (x : K.skeletonLT (n + 1)),
          F (t, ⟨γ • x.1, K.smul_mem_skeletonLT γ x.2⟩) = γ • F (t, x) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | ⟨y⟩
  · exact ⟨c, fun x hx ↦ isEmptyElim (a.below ⟨x, hx⟩), .refl _,
      fun _ x ↦ isEmptyElim (a.below x), fun _ _ x ↦ isEmptyElim (c.toFun x)⟩
  obtain ⟨y⟩ := y
  let h : I × X → Y := fun z ↦ if hx : z.2 ∈ K.skeletonLT n then
    k.homotopy (z.1, ⟨z.2, hx⟩) else if hx : z.2 ∈ K.skeletonLT (n + 1) then
    c.toFun ⟨z.2, hx⟩ else y
  have hl : ∀ t x (hx : x ∈ K.skeletonLT n), h (t, x) = k.homotopy (t, ⟨x, hx⟩) :=
    fun t x hx ↦ dite_eq_left hx
  have h₀ : ∀ x (hx : x ∈ K.skeletonLT (n + 1)), h (0, x) = c.toFun ⟨x, hx⟩ := by
    intro x hx
    by_cases hx' : x ∈ K.skeletonLT n
    · exact (hl 0 x hx').trans ((k.homotopy.map_zero_left _).trans (e x hx').symm)
    · exact (dite_eq_right hx').trans (dite_eq_left hx)
  have hc : ContinuousOn h (univ ×ˢ K.skeletonLT n) := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact (k.homotopy.continuous.comp
      (f := fun z : ↥(univ ×ˢ K.skeletonLT n : Set (I × X)) ↦
        (z.1.1, (⟨z.1.2, z.2.2⟩ : K.skeletonLT n))) (by fun_prop)).congr
      fun z ↦ (hl _ _ z.2.2).symm
  have hg : ∀ (γ : G) t x, x ∈ K.skeletonLT n → h (t, γ • x) = γ • h (t, x) := by
    intro γ t x hx
    rw [hl _ _ (K.smul_mem_skeletonLT γ hx), hl _ _ hx]
    exact k.map_smul γ t ⟨x, hx⟩
  let L := ((K.relSkeletonLT n).isSubcomplex_skeletonLT (n + 1)).toRelGCWComplex
  have hs : (K.relSkeletonLT n).skeletonLT (n + 1) = K.skeletonLT (n + 1) := by
    rw [relSkeletonLT_skeletonLT, Nat.max_eq_left (Nat.le_succ n)]
  have hh : ContinuousOn h ({0} ×ˢ (K.relSkeletonLT n).skeletonLT (n + 1) ∪
      univ ×ˢ K.skeletonLT n) := by
    rw [hs]
    refine ContinuousOn.union_of_isClosed ?_ hc
      (isClosed_singleton.prod (K.isClosed_skeletonLT _))
      (isClosed_univ.prod (K.isClosed_skeletonLT _))
    apply continuousOn_iff_continuous_domRestrict.2
    refine (c.toFun.continuous.comp
      (f := fun z : ↥({0} ×ˢ K.skeletonLT (n + 1) : Set (I × X)) ↦
        (⟨z.1.2, z.2.2⟩ : K.skeletonLT (n + 1))) (by fun_prop)).congr ?_
    rintro ⟨⟨t, x⟩, ht, hx⟩
    change t = 0 at ht
    subst t
    exact (h₀ x hx).symm
  have hhG : ∀ (γ : G) t x, (t, x) ∈ ({0} ×ˢ (K.relSkeletonLT n).skeletonLT (n + 1) ∪
      univ ×ˢ K.skeletonLT n : Set (I × X)) → h (t, γ • x) = γ • h (t, x) := by
    rw [hs]
    rintro γ t x (⟨ht, hx⟩ | ⟨-, hx⟩)
    · change t = 0 at ht
      subst t
      rw [h₀ _ (K.smul_mem_skeletonLT γ hx), h₀ _ hx]
      exact c.map_smul γ ⟨x, hx⟩
    · exact hg γ t x hx
  obtain ⟨H, f, hH, hHG, hHh, hf, hfG, hfb, -, h₁⟩ := L.exists_extend_lift
    (ContinuousMap.id Y) (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _) (fun m j ↦ hasDiskLifting_fixedRestrict_id _ m) h hh hhG
    (fun x ↦ h (1, x)) (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ ⟨mem_univ _, hx⟩) (fun γ ↦ hg γ 1) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ rfl)
  rw [hs] at hH hHG hHh hf hfG h₁
  let d : SkeletonGMap K (Y := Y) n :=
    ⟨⟨fun x ↦ f x, continuousOn_iff_continuous_domRestrict.1 hf⟩, fun γ x ↦ hfG γ x x.2⟩
  have hdb : d.EqOnBelow b := fun x hx ↦
    (hfb x hx).trans ((hl 1 x hx).trans (k.homotopy.map_one_left _))
  let F : c.toFun.Homotopy d.toFun := {
    toFun := fun z ↦ H (z.1, z.2.1)
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hH).comp
      (f := fun z : I × K.skeletonLT (n + 1) ↦ (⟨(z.1, z.2.1), mem_univ _, z.2.2⟩ :
        ↥(univ ×ˢ K.skeletonLT (n + 1)))) (by fun_prop)
    map_zero_left := fun x ↦ (hHh (0, x.1) (.inl ⟨rfl, x.2⟩)).trans (h₀ x.1 x.2)
    map_one_left := fun x ↦ (h₁ x.1 x.2).symm }
  exact ⟨d, hdb, F, fun t x ↦ (hHh (t, x.1) (.inr ⟨mem_univ _, x.2⟩)).trans
    (hl t x.1 x.2), fun γ t x ↦ hHG γ t x.1 x.2⟩

variable (R : Type u) [CommRing R]

/-- The homological difference `d(a,k,b)`. Transport `a` along `k` and subtract `b`
on relative chains. `difference_eq` permits any lift in this construction. -/
def difference (k : a.BelowHomotopy b) : (K.cellularChains R).X n ⟶ homologyRep G R Y n :=
  let E := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  K.differenceCochain R E.choose b E.choose_spec.1

private theorem differenceCochain_self (a : SkeletonGMap K (Y := Y) n) :
    K.differenceCochain R a a (fun _ _ ↦ rfl) = 0 :=
    add_left_cancel ((differenceCochain_add R (a := a) (b := a) (c := a)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans (add_zero _).symm)

/-- The value is independent of the choice of extension. -/
theorem difference_eq (k : a.BelowHomotopy b) (h : c.EqOnBelow b)
    (F : a.toFun.Homotopy c.toFun) (hF : k.Extends F) :
    k.difference R = K.differenceCochain R c b h := by
  let E := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨H, hH, -⟩ := E.choose_spec.2
  have he : E.choose.EqOnBelow c := fun x hx ↦ (E.choose_spec.1 x hx).trans (h x hx).symm
  have e := differenceCochain_transport R (a := a) (b := a) (fun _ _ ↦ rfl) he H F
    (fun t x hx ↦ (hH t ⟨x, hx⟩).trans (hF t ⟨x, hx⟩).symm)
  have z := differenceCochain_self R a
  change K.differenceCochain R E.choose b E.choose_spec.1 = _
  rw [← differenceCochain_add R he h, ← e, z, zero_add]

/-- Recovery of the relative chain difference for a constant homotopy. -/
theorem difference_constant (h : a.EqOnBelow b) :
    (constant h).difference R = K.differenceCochain R a b h :=
  (constant h).difference_eq R h (.refl _) (fun _ _ ↦ rfl)

/-- The constant self-homotopy has zero difference. -/
theorem difference_refl (a : SkeletonGMap K (Y := Y) n) :
    (constant (a := a) (b := a) (fun _ _ ↦ rfl)).difference R = 0 := by
  exact (difference_constant R (a := a) (b := a) (fun _ _ ↦ rfl)).trans
    (differenceCochain_self R a)

/-- A homotopy which extends with both prescribed endpoints has zero difference. -/
theorem difference_zero_of_extends (k : a.BelowHomotopy b) (F : a.toFun.Homotopy b.toFun)
    (hF : k.Extends F) : k.difference R = 0 := by
  exact (k.difference_eq R (c := b) (fun _ _ ↦ rfl) F hF).trans (differenceCochain_self R b)

/-- Reversal negates the difference cochain. -/
theorem difference_symm (k : a.BelowHomotopy b) : k.symm.difference R = -k.difference R := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨g, hga, H, hH, -⟩ := k.symm.exists_lift (c := b) (fun _ _ ↦ rfl)
  have hag : a.EqOnBelow g := fun x hx ↦ (hga x hx).symm
  have e := differenceCochain_transport R hfb hag F.symm H
    (fun t x hx ↦ (hF (unitInterval.symm t) ⟨x, hx⟩).trans (hH t ⟨x, hx⟩).symm)
  rw [k.symm.difference_eq R hga H hH, k.difference_eq R hfb F hF, e]
  apply eq_neg_of_add_eq_zero_left
  exact (differenceCochain_add R hga hag (fun _ _ ↦ rfl)).trans (differenceCochain_self R g)

/-- Concatenation adds the two differences. -/
theorem difference_trans (k : a.BelowHomotopy b) (l : b.BelowHomotopy c) :
    (k.trans l).difference R = k.difference R + l.difference R := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨g, hgc, H, hH, -⟩ := l.exists_lift (c := b) (fun _ _ ↦ rfl)
  obtain ⟨p, hpc, P, hP, -⟩ := l.exists_lift hfb
  have hpg : p.EqOnBelow g := fun x hx ↦ (hpc x hx).trans (hgc x hx).symm
  have e := differenceCochain_transport R hfb hpg P H
    (fun t x hx ↦ (hP t ⟨x, hx⟩).trans (hH t ⟨x, hx⟩).symm)
  have he : (k.trans l).Extends (F.trans P) := by
    intro t x
    change (F.trans P) _ = (k.homotopy.trans l.homotopy) _
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hF _ x, hP _ x]
  rw [(k.trans l).difference_eq R hpc (F.trans P) he, k.difference_eq R hfb F hF,
    l.difference_eq R hgc H hH, e, differenceCochain_add R hpg hgc hpc]

/-- The coboundary formula for an arbitrary homotopy on the lower skeleton. -/
theorem coboundary_difference (k : a.BelowHomotopy b) :
    (K.cellularChains R).d (n + 1) n ≫ k.difference R =
      K.obstructionCochain R a - K.obstructionCochain R b := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  rw [k.difference_eq R hfb F hF, ← K.obstructionCochain_sub_eq R f b hfb,
    K.obstructionCochain_eq_of_homotopic R (g₀ := a) (g₁ := f) ⟨F⟩]

end BelowHomotopy

end TopComb.RelGCWComplex.SkeletonGMap
