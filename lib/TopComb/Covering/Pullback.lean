module

public import TopComb.Covering.Principal
public import TopComb.Index.Sphere
public import TauCeti.Topology.Covering.Pullback

@[expose] public section

/-!
# Pullbacks of covers

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CoverPullback.lean`.
-/

noncomputable section
open Finset
namespace TopComb.ConnectedCover

open Set Topology
variable {E B X G : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
variable {p : C(E,B)}
theorem transport {p : C(E, B)} {τ : C(E, E)} (hp : IsCoveringMap p) (hi : Function.Involutive τ) (deck : ∀ x, p (τ x) = p x)
    (a : C(B, B)) (h : (ContinuousMap.id B).Homotopic a) :
    ∃ u : C(E, E), (∀ x, p (u x) = a (p x)) ∧ ∀ x, u (τ x) = τ (u x) := by
  obtain ⟨H⟩ := h
  let K : C(unitInterval × E, B) := ⟨fun z => H (z.1, p z.2), by fun_prop⟩
  have h0 : ∀ x, K (0, x) = p ((ContinuousMap.id E) x) := fun x => H.map_zero_left (p x)
  let L := hp.liftHomotopy K (ContinuousMap.id E) h0
  have hL (t : unitInterval) (x : E) : p (L (t, x)) = H (t, p x) :=
    congrFun (hp.liftHomotopy_lifts K _ h0) (t, x)
  have hL0 (x : E) : L (0, x) = x := hp.liftHomotopy_zero K _ h0 x
  have heq : (fun z : unitInterval × E => τ (L (z.1, τ z.2))) = L := by
    apply (hp.eq_liftHomotopy_iff h0 _).mpr
    refine ⟨fun x => ?_, ?_, ?_⟩
    · fun_prop
    · funext z
      exact (deck _).trans ((hL _ _).trans (congrArg (fun q => H (z.1, q)) (deck _)))
    · intro x
      change τ (L (0, τ x)) = x
      rw [hL0, hi x]
  refine ⟨⟨fun x => L (1, x), by fun_prop⟩, fun x => (hL 1 x).trans (H.map_one_left _), ?_⟩
  intro x
  have he := congrFun heq (1, τ x)
  change τ (L (1, τ (τ x))) = L (1, τ x) at he
  rw [hi x] at he
  exact he.symm

def Pull (_hp : IsQuotientCoveringMap p G) (g : C(X,B)) := {w : X × E // g w.1 = p w.2}
namespace Pull
variable (hp : IsQuotientCoveringMap p G) (g : C(X,B))
instance : TopologicalSpace (Pull hp g) := inferInstanceAs (TopologicalSpace {w : X × E // g w.1 = p w.2})
instance : MulAction G (Pull hp g) where
  smul t w := ⟨(w.val.1,t • w.val.2),w.property.trans (hp.map_smul t).symm⟩
  one_smul w := Subtype.ext (Prod.ext rfl (one_smul G w.val.2))
  mul_smul t s w := Subtype.ext (Prod.ext rfl (mul_smul t s w.val.2))
def fst : C(Pull hp g,X) := ⟨fun w => w.val.1,continuous_fst.comp continuous_subtype_val⟩
def snd : C(Pull hp g,E) := ⟨fun w => w.val.2,continuous_snd.comp continuous_subtype_val⟩
theorem quotient : IsQuotientCoveringMap (fst hp g) G where
  toIsQuotientMap := (hp.isCoveringMap.pullback_fst g.continuous).isQuotientMap (by
    intro x
    obtain ⟨y,hy⟩ := hp.surjective (g x)
    exact ⟨⟨(x,y),hy.symm⟩,rfl⟩)
  continuous_const_smul t := ((fst hp g).continuous.prodMk ((action hp t).continuous.comp (snd hp g).continuous)).subtype_mk _
  apply_eq_iff_mem_orbit := by
    intro x y
    constructor
    · intro h
      obtain ⟨t,ht⟩ := hp.apply_eq_iff_mem_orbit.mp (x.property.symm.trans ((congrArg g h).trans y.property))
      exact ⟨t,Subtype.ext (Prod.ext h.symm ht)⟩
    rintro ⟨t,rfl⟩
    rfl
  disjoint x := by
    obtain ⟨U,hU,h⟩ := hp.disjoint x.val.2
    refine ⟨(snd hp g) ⁻¹' U,(snd hp g).continuous.continuousAt hU,?_⟩
    rintro t ⟨y,⟨z,hz,rfl⟩,hy⟩
    exact h t ⟨_,⟨z.val.2,hz,rfl⟩,hy⟩

theorem coindex (t : G) (ht : t*t=1) {d : ℕ} (hd : CoindexGE (action hp t) d)
    (f : C(B,X)) (h : (ContinuousMap.id _).Homotopic (g.comp f)) :
    CoindexGE (action (quotient hp g) t) d := by
  have hi : Function.Involutive (action hp t) := by intro x; simp [action,← mul_smul,ht]
  obtain ⟨u,hu,he⟩ := transport hp.isCoveringMap hi (fun _ => hp.map_smul t) (g.comp f) h
  let v : C(E,Pull hp g) := ⟨fun z => ⟨(f (p z),u z),(hu z).symm⟩,
    ((f.continuous.comp p.continuous).prodMk u.continuous).subtype_mk _⟩
  obtain ⟨w,hw⟩ := hd
  refine ⟨v.comp w,fun x => ?_⟩
  change v (w (-x)) = t • v (w x)
  rw [hw]
  exact Subtype.ext (Prod.ext (congrArg f (hp.map_smul t)) (he _))
end Pull
end TopComb.ConnectedCover
