module

public import TopComb.TransformationGroups.UniversalTwisted

/-!
# The Borel construction on a principal space

Tom Dieck, *Transformation Groups*, I(8.17). For a principal space `X` equipped with a
classifying map to `EΓ`, the projection to the orbit space is a homotopy equivalence.
We compare the classifying maps of a bundle on `X` and its quotient on `X/Γ`.
-/

@[expose] public section

noncomputable section

open MulAction SemidirectProduct TauCeti

namespace TopComb

namespace MilnorJoin

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- A map to `EG` gives a countable numeration on the total space. -/
theorem numeration (l : C(X, MilnorJoin G)) (hl : ∀ (g : G) x, l (g • x) = g • l x) :
    ∃ π : PartitionOfUnity ℕ X, (∀ n (g : G) x, π n (g • x) = π n x) ∧
      ∀ n, ∃ s : C({x : X // 0 < π n x}, G),
        ∀ (g : G) x (hx : 0 < π n (g • x.val)), s ⟨g • x.val, hx⟩ = g * s x := by
  let w (n : ℕ) : C(X, ℝ) :=
    ⟨fun x => (l x).weight n, (continuous_weight n).comp l.continuous⟩
  have h0 : ∀ n x, 0 ≤ w n x := fun n x => (l x).nonneg n
  have h1 : ∀ x, HasSum (fun n => w n x) 1 := fun x => (l x).sum
  have hi : ∀ n (g : G) x, w n (g • x) = w n x := by
    intro n g x
    change (l (g • x)).weight n = _
    rw [hl]
    rfl
  refine ⟨doldPartition h0 h1, doldPartition_smul h0 h1 hi, fun n => ?_⟩
  let D := {x : X // 0 < doldPartition h0 h1 n x}
  have hp (x : D) : 0 < (l x.val).weight n :=
    lt_of_le_of_ne (h0 n x.val) (doldPartition_ne_zero h0 h1 x.2.ne').symm
  refine ⟨⟨fun x => (l x.val).label n (hp x),
    (continuous_label n).comp ((l.continuous.comp continuous_subtype_val).subtype_mk hp)⟩, ?_⟩
  intro g x hx
  have he {a b : MilnorJoin G} (h : a = b) (ha : 0 < a.weight n) (hb : 0 < b.weight n) :
      a.label n ha = b.label n hb := by subst b; rfl
  exact he (hl g x.val) (hp ⟨_, hx⟩) (hp x)

/-- The Borel construction of an equivariant map. -/
def borelMap (k : C(X, Y)) (hk : ∀ (g : G) x, k (g • x) = g • k x) :
    C(BalancedProduct G (MilnorJoin G) X, BalancedProduct G (MilnorJoin G) Y) :=
  onOrbits ((ContinuousMap.id _).prodMap k) fun g z => Prod.ext rfl (hk g z.2)

/-- The projection `EG ×_G X → X/G` is a homotopy equivalence if `X` maps to `EG`. -/
theorem borel_projection [IsTopologicalGroup G] [ContinuousConstSMul G X]
    (l : C(X, MilnorJoin G)) (hl : ∀ (g : G) x, l (g • x) = g • l x) :
    ∃ r : ContinuousMap.HomotopyEquiv (BalancedProduct G (MilnorJoin G) X)
      (orbitRel.Quotient G X), ∀ e x, r (BalancedProduct.mk G e x) = Quotient.mk _ x := by
  obtain ⟨s, he, hs, ht⟩ := projection_equiv l hl
  refine ⟨⟨onOrbits ContinuousMap.snd (fun (_ : G) _ => rfl), onOrbits s he,
    homotopy_onOrbits (fun _ => rfl) (fun _ => rfl) ht, ?_⟩, fun _ _ => rfl⟩
  have H := ContinuousMap.HomotopicWith.refl (ContinuousMap.id X)
    (P := fun p => ∀ (g : G) x, p (g • x) = g • p x) (fun _ _ => rfl)
  refine homotopy_onOrbits (fun x => ?_) (fun _ => rfl) H
  exact congrArg (Quotient.mk (orbitRel G X)) (ContinuousMap.congr_fun hs x)

/-- The trivial action used for the Borel construction on `BG`. -/
abbrev trivialAction (Γ X : Type*) [Group Γ] : MulAction Γ X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end MilnorJoin

namespace TwistedBundle

open MilnorJoin

variable {Γ G E X : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace E] [TopologicalSpace X] [MulAction G E] [MulAction Γ E] [MulAction Γ X]
  {p : E → X} (h : IsTwistedBundle (1 : Γ →* MulAut G) p)

local notation "α₀" => (1 : Γ →* MulAut G)

attribute [local instance] joinBaseAction

/-- The quotient classifying map pulled back to `X` and composed with `j` is another
classifying map for the original twisted bundle. Here `L` is the lift on the total
space of the quotient bundle, written as a `Γ`-invariant map on `E`. -/
theorem comparison_join_map (F : C(MilnorJoin G, JoinTotal α₀))
    (j : C(Base G, JoinBase α₀))
    (he : letI := leftAction α₀ (JoinTotal α₀)
          ∀ (g : G) x, F (g • x) = g • F x)
    (hf : letI := rightAction α₀ (JoinTotal α₀)
          ∀ (γ : Γ) x, γ • F x = F x)
    (hj : ∀ x, j (proj G x) = joinProj α₀ (F x))
    (hfix : ∀ (γ : Γ) b, γ • j b = j b)
    (L : C(E, MilnorJoin G)) (k' : C(orbitRel.Quotient Γ X, Base G))
    (hL : ∀ (g : G) x, L (g • x) = g • L x) (hi : ∀ (γ : Γ) x, L (γ • x) = L x)
    (hc : ∀ x, proj G (L x) = k' (Quotient.mk _ (p x))) :
    IsJoinMap h (F.comp L) (j.comp (k'.comp ⟨Quotient.mk _, continuous_quotient_mk'⟩)) := by
  let := leftAction α₀ (JoinTotal α₀)
  let := rightAction α₀ (JoinTotal α₀)
  refine ⟨fun a x => ?_, fun γ b => ?_, fun x => ?_⟩
  · change F (L (a.left • a.right • x)) = a • F (L x)
    rw [hL, hi, he]
    have ha := congrArg (fun z => (inl a.left : G ⋊[α₀] Γ) • z) (hf a.right (L x))
    change (inl a.left : G ⋊[α₀] Γ) • (inr a.right : G ⋊[α₀] Γ) • F (L x) = _ at ha
    rw [← mul_smul, inl_left_mul_inr_right] at ha
    exact ha.symm
  · change j (k' (Quotient.mk _ (γ • b))) = γ • j (k' (Quotient.mk _ b))
    rw [hfix, show Quotient.mk (orbitRel Γ X) (γ • b) = Quotient.mk _ b from
      Quotient.sound (mem_orbit b γ)]
  · change joinProj α₀ (F (L x)) = j (k' (Quotient.mk _ (p x)))
    rw [← hc, hj]

/-- **Tom Dieck I(8.17).** Given classifying maps `k` for the twisted bundle, `k'`
for the quotient bundle, and `l` on the total space of `X → X/Γ`, the two routes
`id ×_Γ k` and `J ∘ [l,k'] ∘ r` are homotopic. The equation specifying `u` is the
pairing `[l,k']` under `EΓ ×_Γ BG ≅ BΓ × BG`. -/
theorem comparison_square [IsTopologicalGroup Γ] (F : C(MilnorJoin G, JoinTotal α₀))
    (j : C(Base G, JoinBase α₀))
    (he : letI := leftAction α₀ (JoinTotal α₀)
          ∀ (g : G) x, F (g • x) = g • F x)
    (hf : letI := rightAction α₀ (JoinTotal α₀)
          ∀ (γ : Γ) x, γ • F x = F x)
    (hj : ∀ x, j (proj G x) = joinProj α₀ (F x))
    (hfix : ∀ (γ : Γ) b, γ • j b = j b)
    (l : C(X, MilnorJoin Γ)) (hl : ∀ (γ : Γ) x, l (γ • x) = γ • l x)
    (K : C(E, JoinTotal α₀)) (k : C(X, JoinBase α₀)) (hk : IsJoinMap h K k)
    (L : C(E, MilnorJoin G)) (k' : C(orbitRel.Quotient Γ X, Base G))
    (hL : ∀ (g : G) x, L (g • x) = g • L x) (hi : ∀ (γ : Γ) x, L (γ • x) = L x)
    (hc : ∀ x, proj G (L x) = k' (Quotient.mk _ (p x))) :
    letI := trivialAction Γ (Base G)
    ∀ J : C(BalancedProduct Γ (MilnorJoin Γ) (Base G),
      BalancedProduct Γ (MilnorJoin Γ) (JoinBase α₀)),
    (∀ e b, J (BalancedProduct.mk Γ e b) = BalancedProduct.mk Γ e (j b)) →
    ∃ (r : ContinuousMap.HomotopyEquiv (BalancedProduct Γ (MilnorJoin Γ) X)
      (orbitRel.Quotient Γ X))
      (u : C(orbitRel.Quotient Γ X, BalancedProduct Γ (MilnorJoin Γ) (Base G))),
      (∀ e x, r (BalancedProduct.mk Γ e x) = Quotient.mk _ x) ∧
      (∀ x, u (Quotient.mk _ x) = BalancedProduct.mk Γ (l x) (k' (Quotient.mk _ x))) ∧
      (borelMap k hk.2.1).Homotopic (J.comp (u.comp r.toFun)) := by
  let := trivialAction Γ (Base G)
  have := h.continuous_base
  intro J hJ
  obtain ⟨r, hr⟩ := borel_projection l hl
  let v := l.prodMk (k'.comp ⟨Quotient.mk (orbitRel Γ X), continuous_quotient_mk'⟩)
  have hv (γ : Γ) (x : X) : v (γ • x) = γ • v x :=
    Prod.ext (hl γ x) (congrArg k' (Quotient.sound (mem_orbit x γ)))
  refine ⟨r, onOrbits v hv, hr, fun _ => rfl, ?_⟩
  have hm := comparison_join_map h F j he hf hj hfix L k' hL hi hc
  obtain ⟨_, A, hA⟩ := join_homotopy h hk hm
  obtain ⟨B⟩ := equivariant_homotopy (f := (ContinuousMap.fst : C(MilnorJoin Γ × X, _)))
    (g := l.comp ContinuousMap.snd) (fun (_ : Γ) _ => rfl) (fun γ x => hl γ x.2)
  let H := B.toHomotopy.prodMk (A.comp (ContinuousMap.Homotopy.refl ContinuousMap.snd))
  have hh (t : unitInterval) (γ : Γ) (x : MilnorJoin Γ × X) : H (t, γ • x) = γ • H (t, x) :=
    Prod.ext (B.prop' t γ x) ((hA t).2.1 γ x.2)
  refine homotopy_onOrbits (fun _ => rfl) (fun z => ?_) ⟨⟨H, hh⟩⟩
  change J (onOrbits v hv (r (BalancedProduct.mk Γ z.1 z.2))) =
    BalancedProduct.mk Γ (l z.2) (j (k' (Quotient.mk _ z.2)))
  rw [hr]
  exact hJ _ _

end TwistedBundle

end TopComb
