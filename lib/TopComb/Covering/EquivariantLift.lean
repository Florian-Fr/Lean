module

public import TopComb.Covering.FreeModels
public import TopComb.Covering.Dold
public import TopComb.Covering.Principal
public import TopComb.Covering.Pullback

@[expose] public section

/-!
# Equivariant lifts

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/EquivariantLift.lean`.
-/

noncomputable section
namespace TopComb.EquivariantMorse
open Set Topology ConnectedCover Sampling ContinuousMap TauCeti
variable {G M B X T : Type} [Group G] [TopologicalSpace M] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace T] [MulAction G M]

theorem GHomotopic.symm [MulAction G X] {f g : C(X,M)} (h : GHomotopic G f g) : GHomotopic G g f := by
  obtain ⟨H,h⟩ := h
  exact ⟨H.symm,fun t => h (unitInterval.symm t)⟩
theorem GHomotopic.post [MulAction G X] [MulAction G T] {f g : C(X,M)} (h : GHomotopic G f g)
    (j : C(M,T)) (hj : Equivariant G j) : GHomotopic G (j.comp f) (j.comp g) :=
  h.comp (f := ContinuousMap.id _) (g := j) (fun _ _ => rfl) hj
theorem GHomotopic.pre [MulAction G X] [MulAction G T] {f g : C(X,M)} (h : GHomotopic G f g)
    (j : C(T,X)) (hj : Equivariant G j) : GHomotopic G (f.comp j) (g.comp j) :=
  h.comp (f := j) (g := ContinuousMap.id _) hj (fun _ _ => rfl)

variable {p : C(M,B)} (hp : IsQuotientCoveringMap p G)
include hp in
theorem invariant (g : G) (x : M) : p (g • x) = p x := hp.apply_eq_iff_mem_orbit.mpr ⟨g,rfl⟩

include hp in
theorem equivariant_end [MulAction G X] (q : C(X,T)) (hq : ∀ (g : G) x,q (g • x)=q x)
    (j : C(X,M)) (hj : Equivariant G j) {a b : C(T,B)} (hab : a.Homotopic b) (init : ∀ x,p (j x)=a (q x)) :
    ∃ v : C(X,M),Equivariant G v ∧ (∀ x,p (v x)=b (q x)) ∧ GHomotopic G j v := by
  obtain ⟨H⟩ := hab
  let K : C(unitInterval × X,B) := ⟨fun z => H (z.1,q z.2),by fun_prop⟩
  have h0 (x) : K (0,x)=p (j x) := (H.map_zero_left _).trans (init x).symm
  let L := hp.isCoveringMap.liftHomotopy K j h0
  have lift (t : unitInterval) (x : X) : p (L (t,x)) = H (t,q x) :=
    congrFun (hp.isCoveringMap.liftHomotopy_lifts K j h0) (t,x)
  have zero (x) : L (0,x)=j x := hp.isCoveringMap.liftHomotopy_zero K j h0 x
  have equiv (t : unitInterval) : Equivariant G (fun x => L (t,x)) := by
    intro g x
    have hm : (fun u => L (u,g • x)) = (fun u => (action hp g) (L (u,x))) := by
      apply hp.isCoveringMap.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0
      · change L (0,g • x)=g • L (0,x)
        rw [zero,zero,hj]
      funext u
      change p (L (u,g • x)) = p (g • L (u,x))
      rw [invariant hp,lift,lift,hq]
    exact congrFun hm t
  let v : C(X,M) := ⟨fun x => L (1,x),by fun_prop⟩
  exact ⟨v,equiv 1,fun x => (lift 1 x).trans (H.map_one_left _),⟨L,zero,fun _ => rfl⟩,equiv⟩

include hp in
theorem fiber_inverse [Fintype G] (u : C(M,M)) (hu : Equivariant G u) (h : ∀ x,p (u x)=p x) :
    ∃ v : C(M,M),Equivariant G v ∧ v.comp u = ContinuousMap.id M := by
  let f : ℕ → C(M,M) := fun i => ⟨(u^[i]),u.continuous.iterate i⟩
  have he (i : ℕ) : Equivariant G (f i) := by
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih => exact fun t x => (congrArg (f i) (hu t x)).trans (ih t (u x))
  refine ⟨f (Fintype.card G-1),he _,ContinuousMap.ext fun x => ?_⟩
  obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp (h x)
  have hi (i : ℕ) : f i x = g^i • x := by
    induction i with
    | zero => simp [f]
    | succ i ih =>
      change f i (u x) = _
      rw [←hg,he,ih,pow_succ',mul_smul]
  change f (Fintype.card G-1+1) x=x
  rw [Nat.sub_add_cancel Fintype.card_pos,hi,pow_card_eq_one,one_smul]

/-- The two base homotopies lift equivariantly. Their composites can
differ by a vertical automorphism, whose order divides the group order. -/
theorem covers_lift : CoverLiftInput := by
  intro G _ _ M B X _ _ _ _ p hp e
  let q := Pull.fst hp e.toFun
  let s := Pull.snd hp e.toFun
  let hq := Pull.quotient hp e.toFun
  have hs : Equivariant G s := fun _ _ => rfl
  obtain ⟨v,hv,hvp,h⟩ := equivariant_end hp p (invariant hp) (ContinuousMap.id M) (fun _ _ => rfl)
    e.right_inv.symm (fun _ => rfl)
  let j : C(M,Pull hp e.toFun) :=
    ⟨fun x => ⟨(e.invFun (p x),v x),(hvp x).symm⟩,((e.invFun.continuous.comp p.continuous).prodMk v.continuous).subtype_mk _⟩
  have hj : Equivariant G j := fun g x => Subtype.ext (Prod.ext (congrArg e.invFun (invariant hp g x)) (hv g x))
  have hjr : GHomotopic G (s.comp j) (ContinuousMap.id M) := h.symm
  obtain ⟨u,hu,hup,h'⟩ := equivariant_end hq q (invariant hq) (j.comp s)
    (fun g x => (congrArg j (hs g x)).trans (hj g (s x))) e.left_inv (fun x => congrArg e.invFun x.property.symm)
  obtain ⟨u',hu',hh⟩ := fiber_inverse hq u hu hup
  let i := u'.comp j
  have hil : GHomotopic G (i.comp s) (ContinuousMap.id _) := by
    have he := h'.post u' hu'
    rw [hh] at he;exact he
  have he : Equivariant G i := fun g x => (congrArg u' (hj g x)).trans (hu' g (j x))
  have hji : GHomotopic G j i := (hil.pre j hj).symm.trans (hjr.post i he)
  exact ⟨j,hj,hjr,(hji.pre s hs).trans hil⟩
end TopComb.EquivariantMorse
