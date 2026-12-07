module

public import TopologicalFLM.UniformCover
public import TopologicalFLM.InvariantMorse

@[expose] public section
noncomputable section
namespace TopologicalFLM.EquivariantMorse

open Set Topology ConnectedCover Sampling ContinuousMap TauCeti
open scoped Manifold ContDiff
variable {G M N : Type} [Group G] [TopologicalSpace M] [TopologicalSpace N] [MulAction G M] [MulAction G N]

def GHomotopic (G : Type) {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [SMul G M] [SMul G N]
    (f g : C(M,N)) : Prop := ∃ H : f.Homotopy g, ∀ t, Equivariant G (fun x => H (t,x))

/-- A finite free G-CW model given by its quotient CW complex and the
principal covering projection. Cells upstairs are the lifts of cells downstairs. -/
structure FreeModel (G : Type) [Group G] (d : ℕ) where
  base : FiniteModel.{0} d
  total : Type
  [top : TopologicalSpace total]
  [act : MulAction G total]
  projection : C(total,base.set)
  cover : IsQuotientCoveringMap projection G
attribute [instance] FreeModel.top FreeModel.act

def HasModel (G : Type) [Group G] (M : Type) [TopologicalSpace M] [MulAction G M] (d : ℕ) :=
  ∃ (Z : FreeModel G d) (j : C(M,Z.total)) (v : C(Z.total,M)), Equivariant G j ∧ Equivariant G v ∧
    GHomotopic G (v.comp j) (ContinuousMap.id M) ∧ GHomotopic G (j.comp v) (ContinuousMap.id Z.total)

/-- Hatcher, Prop. 1.30 and appendix Ex. 1. The canonical map from the
pullback along a homotopy equivalence has an equivariant homotopy inverse. -/
def CoverLiftInput := ∀ (G : Type) [Group G] [Fintype G] (M B X : Type)
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace X] [MulAction G M]
  (p : C(M,B)) (hp : IsQuotientCoveringMap p G) (e : HomotopyEquiv X B),
  ∃ j : C(M,Pull hp e.toFun), Equivariant G j ∧
    GHomotopic G ((Pull.snd hp e.toFun).comp j) (ContinuousMap.id M) ∧
    GHomotopic G (j.comp (Pull.snd hp e.toFun)) (ContinuousMap.id _)

theorem lift_model [Fintype G] (lift : CoverLiftInput) {B : Type} [TopologicalSpace B]
    {p : C(M,B)} (hp : IsQuotientCoveringMap p G) {d : ℕ} (h : Factorization.Model B d) :
    HasModel G M d := by
  obtain ⟨W,_,_,_,_,⟨e⟩,hd⟩ := h
  let Z : FiniteModel d := { space := W,set := Set.univ,dim := hd }
  let a : HomotopyEquiv Z.set B := (Homeomorph.Set.univ W).toHomotopyEquiv.trans e
  let T : FreeModel G d := ⟨Z,Pull hp a.toFun,Pull.fst hp a.toFun,Pull.quotient hp a.toFun⟩
  obtain ⟨j,hj,h,h'⟩ := lift G M B Z.set _ hp a
  exact ⟨T,j,Pull.snd hp a.toFun,hj,fun _ _ => rfl,h,h'⟩

def Stable (G : Type) {M : Type} [SMul G M] (S : Set M) := ∀ (g : G) x,x ∈ S → g • x ∈ S
@[instance_reducible] def Stable.act {S : Set M} (h : Stable G S) : MulAction G S where
  smul g x := ⟨g • x.val,h g _ x.2⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

def Band (G : Type) [Group G] (M : Type) [TopologicalSpace M] [MulAction G M] (S T : Set M) (d : ℕ) :=
  ∃ (W : Set M) (h : Stable G W), S ⊆ W ∧ W ⊆ T ∧ letI := h.act; HasModel G W d

theorem restrict_cover {B : Type} [TopologicalSpace B] {p : C(M,B)} (hp : IsQuotientCoveringMap p G)
    (S : Set B) (h : Stable G (p ⁻¹' S)) :
    letI := h.act
    IsQuotientCoveringMap (fun x : ↥(p ⁻¹' S) => (⟨p x.val,x.2⟩ : S)) G := by
  let _ := h.act
  refine { toIsQuotientMap := (hp.isCoveringMap.restrictPreimage S).isQuotientMap ?_
           continuous_const_smul := fun t => ((action hp t).continuous.comp continuous_subtype_val).subtype_mk _
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro x
    obtain ⟨y,hy⟩ := hp.surjective x.val
    exact ⟨⟨y,show p y ∈ S from hy.symm ▸ x.2⟩,Subtype.ext hy⟩
  · intro x y
    constructor
    · intro he
      obtain ⟨t,ht⟩ := hp.apply_eq_iff_mem_orbit.mp (congrArg Subtype.val he)
      exact ⟨t,Subtype.ext ht⟩
    rintro ⟨t,rfl⟩
    exact Subtype.ext (hp.map_smul t)
  intro x
  obtain ⟨U,hU,hd⟩ := hp.disjoint x.val
  refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt hU,?_⟩
  rintro t ⟨y,⟨z,hz,rfl⟩,hy⟩
  exact hd t ⟨_,⟨z.val,hz,rfl⟩,hy⟩

theorem GHomotopic.comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    {u v : C(M,N)} (h : GHomotopic G u v) {f : C(X,M)} {g : C(N,Y)}
    (hf : Equivariant G f) (hg : Equivariant G g) : GHomotopic G ((g.comp u).comp f) ((g.comp v).comp f) := by
  obtain ⟨H,he⟩ := h
  refine ⟨((ContinuousMap.Homotopy.refl g).comp H).comp (ContinuousMap.Homotopy.refl f),fun t a x => ?_⟩
  change g (H (t,f (a • x))) = a • g (H (t,f x))
  rw [hf]; exact (congrArg g (he t a (f x))).trans (hg _ _)

theorem GHomotopic.trans {u v w : C(M,N)} (h : GHomotopic G u v) (h' : GHomotopic G v w) : GHomotopic G u w := by
  obtain ⟨H,he⟩ := h
  obtain ⟨K,ke⟩ := h'
  refine ⟨H.trans K, fun t a x => ?_⟩
  dsimp only
  rw [Homotopy.trans_apply,Homotopy.trans_apply]
  split <;> first | exact he _ _ _ | exact ke _ _ _

theorem HasModel.transfer {d} (h : HasModel G M d) (e : M ≃ₜ N) (he : Equivariant G e) (hi : Equivariant G e.symm) :
    HasModel G N d := by
  obtain ⟨Z,j,v,hj,hv,h,h'⟩ := h
  let f : C(M,N) := ⟨e,e.continuous⟩
  let g : C(N,M) := ⟨e.symm,e.symm.continuous⟩
  refine ⟨Z,j.comp g,f.comp v,fun t x => (congrArg j (hi t x)).trans (hj _ _),
    fun t x => (congrArg e (hv t x)).trans (he _ _),?_,?_⟩
  · have ht := h.comp (f := g) (g := f) hi he
    rw [show (f.comp (ContinuousMap.id _)).comp g = ContinuousMap.id _ from ContinuousMap.ext (fun x => e.apply_symm_apply x)] at ht
    exact ht
  rw [show (j.comp g).comp (f.comp v) = j.comp v from ContinuousMap.ext (fun x => congrArg j (e.symm_apply_apply _))]
  exact h'
end TopologicalFLM.EquivariantMorse
