module

public import TopComb.Hedetniemi.KU.Cover
public import TopComb.TransformationGroups.SigmaSpaceAdjunction
public import TopComb.Hedetniemi.Endgame.SphereProduct
public import TopComb.Index.Spaces
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# The compact Hausdorff double mapping cylinder

The double mapping cylinder of two maps from a compact Hausdorff space is compact Hausdorff, with a
continuous free involution when the maps are odd. Its quotient projection is proper, and remains a
quotient after taking the product with an arbitrary space.
-/

@[expose] public section

noncomputable section
open Set Topology
open scoped unitInterval
open TopComb TopComb.Hedetniemi Examples
namespace TopComb.Hedetniemi.Endgame

section Cylinder
variable {A D : Type*} [TopologicalSpace A] [TopologicalSpace D]
  (f c : C(D,A))

/-- A continuous map on the cylinder from compatible maps on its pieces. -/
def cylinderDesc {T : Type*} [TopologicalSpace T]
    (g : C(A,T)) (h : C(D×I,T))
    (h0 : ∀ d, h (d,0)=g (f d)) (h1 : ∀ d, h (d,1)=g (c d)) :
    C(Cylinder f c,T) :=
  ⟨Quot.lift (Sum.elim g h) (fun a b hab => by
    cases hab with
    | zero d => exact h0 d
    | one d => exact h1 d),
   continuous_quot_lift _ (g.continuous.sumElim h.continuous)⟩

@[simp] theorem cylinderDesc_left {T : Type*} [TopologicalSpace T]
    (g : C(A,T)) (h : C(D×I,T)) (h0) (h1) (a : A) :
    cylinderDesc f c g h h0 h1 (Cylinder.left f c a) = g a := rfl

@[simp] theorem cylinderDesc_middle {T : Type*} [TopologicalSpace T]
    (g : C(A,T)) (h : C(D×I,T)) (h0) (h1) (d : D) (t : I) :
    cylinderDesc f c g h h0 h1 (Cylinder.middle f c (d,t)) = h (d,t) := rfl

theorem cylinder_cases (y : Cylinder f c) :
    (∃ a, Cylinder.left f c a = y) ∨
    (∃ d t, t≠0 ∧ t≠1 ∧ Cylinder.middle f c (d,t)=y) := by
  refine Quot.inductionOn y ?_
  intro p
  cases p with
  | inl a => exact Or.inl ⟨a,rfl⟩
  | inr p =>
    obtain ⟨d,t⟩ := p
    by_cases ht0 : t=0
    · subst t
      exact Or.inl ⟨f d,(Cylinder.middle_zero f c d).symm⟩
    by_cases ht1 : t=1
    · subst t
      exact Or.inl ⟨c d,(Cylinder.middle_one f c d).symm⟩
    · exact Or.inr ⟨d,t,ht0,ht1,rfl⟩

section Hausdorff
variable [CompactSpace A] [T2Space A] [CompactSpace D] [T2Space D]

private def endpointSet : Set (D×I) := {p | p.2=0 ∨ p.2=1}

omit [CompactSpace D] [T2Space D] in
private theorem endpointSet_closed : IsClosed (endpointSet (D:=D)) := by
  exact (isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

omit [CompactSpace A] [T2Space A] in
/-- Every interior point can be separated from every different point by
a real function, vanishing on the entire glued sphere. -/
private theorem separate_interior (d : D) (t : I) (ht0 : t≠0) (ht1 : t≠1)
    (z : Cylinder f c) (hz : Cylinder.middle f c (d,t) ≠ z) :
    ∃ g : C(Cylinder f c,ℝ), g (Cylinder.middle f c (d,t)) ≠ g z := by
  have hp : (d,t) ∉ endpointSet := fun h => h.elim ht0 ht1
  rcases cylinder_cases f c z with ⟨a,rfl⟩ | ⟨d',t',_,_,rfl⟩
  · obtain ⟨h,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
      (endpointSet_closed (D:=D)) isClosed_singleton (disjoint_singleton_right.mpr hp)
    let g := cylinderDesc f c (0 : C(A,ℝ)) h
      (fun d => h0 (Or.inl rfl)) (fun d => h0 (Or.inr rfl))
    refine ⟨g,?_⟩
    change h (d,t) ≠ (0:ℝ)
    rw [h1 (by simp)]
    exact one_ne_zero
  · have hne : (d,t) ≠ (d',t') := fun h => hz (congrArg (Cylinder.middle f c) h)
    obtain ⟨h,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
      ((endpointSet_closed (D:=D)).union (isClosed_singleton (x:=(d',t'))))
      (isClosed_singleton (x := (d,t))) (by
        rw [disjoint_singleton_right]
        exact fun hh => hh.elim hp (fun he => hne (Set.mem_singleton_iff.mp he)))
    let g := cylinderDesc f c (0 : C(A,ℝ)) h
      (fun d => h0 (Or.inl (Or.inl rfl))) (fun d => h0 (Or.inl (Or.inr rfl)))
    refine ⟨g,?_⟩
    change h (d,t) ≠ h (d',t')
    rw [h1 (by simp),h0 (Or.inr rfl)]
    exact one_ne_zero

/-- The exact double mapping cylinder is Hausdorff for compact Hausdorff
source and target. This is proved without changing its quotient model. -/
theorem cylinder_t2 : T2Space (Cylinder f c) := by
  apply TopComb.AdjunctionSpace.t2Space_of_separating
  intro z w hzw
  rcases cylinder_cases f c z with ⟨a,rfl⟩ | ⟨d,t,ht0,ht1,rfl⟩
  · rcases cylinder_cases f c w with ⟨b,rfl⟩ | ⟨d,t,ht0,ht1,rfl⟩
    · have hab : a≠b := fun h => hzw (congrArg (Cylinder.left f c) h)
      obtain ⟨g,hg0,hg1,_⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x:=a)) (isClosed_singleton (x:=b)) (disjoint_singleton.mpr hab)
      let h : C(D×I,ℝ) :=
        ⟨fun p => (1-(p.2:ℝ))*g (f p.1)+(p.2:ℝ)*g (c p.1),by fun_prop⟩
      let G := cylinderDesc f c g h (fun d => by simp [h]) (fun d => by simp [h])
      refine ⟨G,?_⟩
      change g a ≠ g b
      rw [hg0 (by simp),hg1 (by simp)]
      exact zero_ne_one
    · obtain ⟨g,hg⟩ := separate_interior f c d t ht0 ht1 _ hzw.symm
      exact ⟨g,hg.symm⟩
  · exact separate_interior f c d t ht0 ht1 w hzw

end Hausdorff

section Product
variable [CompactSpace A] [T2Space A] [CompactSpace D] [T2Space D]
  {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
  (g : C(A×X,T)) (h : C((D×I)×X,T))
  (h0 : ∀ d x, h ((d,0),x)=g (f d,x))
  (h1 : ∀ d x, h ((d,1),x)=g (c d,x))

/-- Representative map on the product of the disjoint union and arbitrary X. -/
def cylinderProductRep : C((A ⊕ (D×I))×X,T) :=
  ⟨fun p => Sum.elim (fun a => g (a,p.2)) (fun a => h (a,p.2)) p.1,by
    have hc := (g.continuous.sumElim h.continuous).comp
      (Homeomorph.sumProdDistrib (X:=A) (Y:=D×I) (Z:=X)).continuous
    convert hc using 1
    funext p
    obtain ⟨p,x⟩ := p
    cases p <;> rfl⟩

/-- The product of the quotient map onto the double mapping cylinder with the identity of `X`. -/
def cylinderProductProjection : C((A ⊕ (D×I))×X,Cylinder f c×X) :=
  ⟨Prod.map (Cylinder.q f c) id,(Cylinder.continuous_q f c).prodMap continuous_id⟩

theorem cylinderProductProjection_quotient :
    IsQuotientMap (cylinderProductProjection (X:=X) f c) := by
  have := cylinder_t2 f c
  have hp : IsProperMap (cylinderProductProjection (X:=X) f c) :=
    (Cylinder.continuous_q f c).isProperMap.prodMap isProperMap_id
  exact hp.isClosedMap.isQuotientMap hp.continuous
    (Function.Surjective.prodMap (fun p => Quot.inductionOn p fun a => ⟨a,rfl⟩)
      Function.surjective_id)

include h0 h1 in
omit [CompactSpace A] [T2Space A] [CompactSpace D] [T2Space D] in
theorem cylinderProductRep_normal (p : A ⊕ (D×I)) (x : X) :
    cylinderProductRep g h (p,x) = cylinderProductRep g h (Cylinder.normal f c p,x) := by
  cases p with
  | inl a => rfl
  | inr p =>
    obtain ⟨d,t⟩ := p
    by_cases ht0 : t=0
    · subst t
      change h ((d,0),x) = cylinderProductRep g h (Cylinder.normal f c (Sum.inr (d,0)),x)
      simpa [Cylinder.normal,cylinderProductRep] using h0 d x
    by_cases ht1 : t=1
    · subst t
      simpa [Cylinder.normal,cylinderProductRep] using h1 d x
    · simp [Cylinder.normal,ht0,ht1]

include h0 h1 in
omit [CompactSpace A] [T2Space A] [CompactSpace D] [T2Space D] in
theorem cylinderProductRep_factors :
    Function.FactorsThrough (cylinderProductRep g h) (cylinderProductProjection f c) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ he
  have hxy : x=y := congrArg Prod.snd he
  subst y
  have hpq : Cylinder.normal f c p = Cylinder.normal f c q :=
    congrArg (Cylinder.normalQ f c) (congrArg Prod.fst he)
  calc cylinderProductRep g h (p,x) = cylinderProductRep g h (Cylinder.normal f c p,x) :=
      cylinderProductRep_normal f c g h h0 h1 p x
    _ = cylinderProductRep g h (Cylinder.normal f c q,x) := by rw [hpq]
    _ = cylinderProductRep g h (q,x) := (cylinderProductRep_normal f c g h h0 h1 q x).symm

/-- Product descent without the locally compact parameter restriction.
The quotient projection is proper because the cylinder domain is compact
and its target Hausdorff. -/
def unrestrictedProductMap : C(Cylinder f c × X,T) :=
  (cylinderProductProjection_quotient (X:=X) f c).lift
    (cylinderProductRep g h) (cylinderProductRep_factors f c g h h0 h1)

theorem unrestrictedProductMap_spec (p : A ⊕ (D×I)) (x : X) :
    unrestrictedProductMap f c g h h0 h1 (Cylinder.q f c p,x) =
      cylinderProductRep g h (p,x) :=
  DFunLike.congr_fun
    ((cylinderProductProjection_quotient (X:=X) f c).lift_comp
      (cylinderProductRep g h) (cylinderProductRep_factors f c g h h0 h1)) (p,x)

@[simp] theorem unrestrictedProductMap_left (a : A) (x : X) :
    unrestrictedProductMap f c g h h0 h1 (Cylinder.left f c a,x)=g (a,x) :=
  unrestrictedProductMap_spec f c g h h0 h1 (.inl a) x

@[simp] theorem unrestrictedProductMap_middle (d : D) (t : I) (x : X) :
    unrestrictedProductMap f c g h h0 h1 (Cylinder.middle f c (d,t),x)=h ((d,t),x) :=
  unrestrictedProductMap_spec f c g h h0 h1 (.inr (d,t)) x

theorem unrestrictedProductMap_equivariant
    (τA : C(A,A)) (τD : C(D,D))
    (hf : ∀ d, f (τD d)=τA (f d)) (hc : ∀ d, c (τD d)=τA (c d))
    (τX : X→X) (τT : T→T)
    (hg : ∀ a x, g (τA a,τX x)=τT (g (a,x)))
    (hh : ∀ d t x, h ((τD d,t),τX x)=τT (h ((d,t),x)))
    (p : Cylinder f c) (x : X) :
    unrestrictedProductMap f c g h h0 h1 (Cylinder.act f c τA τD hf hc p,τX x)=
      τT (unrestrictedProductMap f c g h h0 h1 (p,x)) := by
  refine Quot.inductionOn p ?_
  intro a
  cases a with
  | inl a =>
    change unrestrictedProductMap f c g h h0 h1
      (Cylinder.left f c (τA a),τX x) =
      τT (unrestrictedProductMap f c g h h0 h1 (Cylinder.left f c a,x))
    rw [unrestrictedProductMap_left,unrestrictedProductMap_left,hg]
  | inr dt =>
    change unrestrictedProductMap f c g h h0 h1
      (Cylinder.middle f c (τD dt.1,dt.2),τX x) =
      τT (unrestrictedProductMap f c g h h0 h1 (Cylinder.middle f c dt,x))
    rw [unrestrictedProductMap_middle,unrestrictedProductMap_middle,hh]

end Product

section Action
variable (τA : C(A,A)) (τD : C(D,D))
  (hf : ∀ d, f (τD d)=τA (f d)) (hc : ∀ d, c (τD d)=τA (c d))
  (hA : Function.Involutive τA) (hD : Function.Involutive τD)

/-- The ordinary units action on the actual cylinder quotient. -/
@[instance_reducible] def cylinderUnitsAction : MulAction ℤˣ (Cylinder f c) :=
  Z2.ofInvolution (Cylinder.act f c τA τD hf hc)
    (Cylinder.act_involutive f c τA τD hf hc hA hD)

theorem cylinderUnits_neg (p : Cylinder f c) :
    letI := cylinderUnitsAction f c τA τD hf hc hA hD
    (-1:ℤˣ) • p = Cylinder.act f c τA τD hf hc p :=
  Z2.ofInvolution_neg_one_smul (Cylinder.act_involutive f c τA τD hf hc hA hD) p

theorem cylinderUnits_cont :
    letI := cylinderUnitsAction f c τA τD hf hc hA hD
    ContinuousConstSMul ℤˣ (Cylinder f c) :=
  Z2.continuousConstSMul_ofInvolution
    (Cylinder.act_involutive f c τA τD hf hc hA hD)
    (Cylinder.act f c τA τD hf hc).continuous

theorem cylinderUnits_free (ha : ∀ a,τA a≠a) (hd : ∀ d,τD d≠d) :
    letI := cylinderUnitsAction f c τA τD hf hc hA hD
    IsCancelSMul ℤˣ (Cylinder f c) := by
  let := cylinderUnitsAction f c τA τD hf hc hA hD
  exact Z2.isCancelSMul_of_ne (fun p => by
    rw [cylinderUnits_neg f c τA τD hf hc hA hD]
    exact Cylinder.act_free f c τA τD hf hc ha hd p)

/-- A sphere included into the target piece gives the same coindex bound on
the cylinder, as an actual equivariant map. -/
theorem cylinderCoindexGE {n : ℕ} (e : C(Sphere n,A))
    (he : ∀ x, e (-x)=τA (e x)) :
    letI := cylinderUnitsAction f c τA τD hf hc hA hD
    Z2.CoindexGE (Cylinder f c) n := by
  let := cylinderUnitsAction f c τA τD hf hc hA hD
  refine ⟨(Cylinder.left f c).comp e,fun x => ?_⟩
  change Cylinder.left f c (e (-x)) = (-1:ℤˣ) • Cylinder.left f c (e x)
  rw [he,cylinderUnits_neg f c τA τD hf hc hA hD,Cylinder.act_left]

/-- Nonexistence of odd sphere maps in the raw cylinder convention gives
the ordinary mapping-index obstruction. -/
theorem cylinderNotIndexLE {N : ℕ}
    (h : ∀ g : C(Cylinder f c,Sphere N),
      ¬(∀ p,g (Cylinder.act f c τA τD hf hc p)=-g p)) :
    letI := cylinderUnitsAction f c τA τD hf hc hA hD
    ¬Z2.IndexLE (Cylinder f c) N := by
  let := cylinderUnitsAction f c τA τD hf hc hA hD
  intro hN
  obtain ⟨g⟩ := exists_sphereMap hN
  apply h g.toContinuousMap
  intro p
  rw [← cylinderUnits_neg f c τA τD hf hc hA hD p,g.map_smul',TauCeti.Sphere.neg_one_smul]

/-- The actual odd sphere map on the parameter product, with no local
compactness restriction on the parameter space. -/
theorem cylinderProductIndexLE [CompactSpace A] [T2Space A] [CompactSpace D] [T2Space D]
    {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]
    {n : ℕ}
    (g : C(A×X,Sphere n)) (h : C((D×I)×X,Sphere n))
    (h0 : ∀ d x, h ((d,0),x)=g (f d,x))
    (h1 : ∀ d x, h ((d,1),x)=g (c d,x))
    (hg : ∀ a x, g (τA a,(-1:ℤˣ) • x) = -g (a,x))
    (hh : ∀ d t x, h ((τD d,t),(-1:ℤˣ) • x) = -h ((d,t),x)) :
    letI := cylinderUnitsAction f c τA τD hf hc hA hD
    Z2.IndexLE (X × Cylinder f c) n := by
  let := cylinderUnitsAction f c τA τD hf hc hA hD
  let G := unrestrictedProductMap f c g h h0 h1
  let F : C(X × Cylinder f c,Sphere n) := G.comp ⟨Prod.swap,continuous_swap⟩
  refine ⟨⟨fun p => (F p).val,continuous_subtype_val.comp F.continuous⟩,
    fun p => by change ‖(F p).val‖=1; simpa only [Metric.mem_sphere,dist_zero_right] using
        (F p).property,?_⟩
  intro p
  change (G ((-1:ℤˣ) • p.2,(-1:ℤˣ) • p.1)).val = -(G (p.2,p.1)).val
  rw [cylinderUnits_neg f c τA τD hf hc hA hD]
  have eq := unrestrictedProductMap_equivariant f c g h h0 h1 τA τD hf hc
    (fun x => (-1:ℤˣ) • x) Neg.neg hg hh p.2 p.1
  exact congrArg Subtype.val eq

end Action
end Cylinder
end TopComb.Hedetniemi.Endgame
