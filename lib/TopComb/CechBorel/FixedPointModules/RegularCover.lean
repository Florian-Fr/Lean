module

public import TopComb.CechBorel.FixedPointModules.TraceOne
public import TopComb.SerreGeneralGroups.SimplexCochains

/-!
# The cohomology of regular covers and invariant classes

Let `P → Q` be a map of pairs of simplicial sets, and let a group `G` act on `P` such that the
simplices of `Q` are the orbits of the simplices of `P`, all with the same isotropy group `N`, and
such that the subcomplex of `P` is the inverse image of the subcomplex of `Q`
(`TopComb.FixedPointModules.PairCover`). Suppose that `G/N` is finite and that every cohomology
group `Hⁿ(P; K)` with coefficients in a field `K` has an endomorphism of trace one, for instance,
that it is a projective module over the group ring of `G/N`. Then `Hⁿ(Q; K) → Hⁿ(P; K)` is injective
and its image consists of the invariant classes
(`TopComb.FixedPointModules.PairCover.injective`,
`TopComb.FixedPointModules.PairCover.exists_eq_iff`).

The cochains of `Q` are the invariant cochains of `P`, and the cochains of `P` have an endomorphism
of trace one, the restriction to a set of representatives of the orbits of simplices; so the
statement follows from `TopComb.CechBorel.FixedPointModules.TraceOne`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial SSet TauCeti HomologicalComplex

namespace TopComb.FixedPointModules

/-- **Regular covers of pairs of simplicial sets**: a map `P → Q` and an action of a group `G` on
`P` such that the simplices of `Q` are the orbits of the simplices of `P`, all isotropy groups of
simplices are equal to `N`, and the subcomplex of `P` is the inverse image of the subcomplex
of `Q`. -/
structure PairCover (G : Type) [Group G] (N : Subgroup G) (P Q : SSetPair.{0}) where
  /-- The action of a group element on the total space. -/
  act : G → (P ⟶ P)
  act_one : act 1 = 𝟙 P
  act_mul : ∀ g h, act (g * h) = act h ≫ act g
  /-- The projection onto the base. -/
  proj : P ⟶ Q
  act_proj : ∀ g, act g ≫ proj = proj
  surjective : ∀ n : ℕ, Function.Surjective (proj.right.app (op ⦋n⦌))
  exists_act : ∀ (n : ℕ) (σ σ' : P.right _⦋n⦌),
    proj.right.app (op ⦋n⦌) σ = proj.right.app (op ⦋n⦌) σ' →
      ∃ g, (act g).right.app (op ⦋n⦌) σ = σ'
  mem_sub : ∀ (n : ℕ) (σ : P.right _⦋n⦌),
    proj.right.app (op ⦋n⦌) σ ∈ (pairSub Q).obj (op ⦋n⦌) → σ ∈ (pairSub P).obj (op ⦋n⦌)
  act_eq_id : ∀ g ∈ N, act g = 𝟙 P
  mem_of_fixed : ∀ (n : ℕ) (g : G) (σ : P.right _⦋n⦌),
    (act g).right.app (op ⦋n⦌) σ = σ → g ∈ N

namespace PairCover

variable {G : Type} [Group G] {N : Subgroup G} {P Q : SSetPair.{0}} (C : PairCover G N P Q)

/-! ### The representations on cochains and on cohomology -/

/-- The action on simplices. -/
def move (n : ℕ) (g : G) (σ : P.right _⦋n⦌) : P.right _⦋n⦌ := (C.act g).right.app (op ⦋n⦌) σ

/-- The unit element acts trivially on simplices. -/
theorem move_one (n : ℕ) (σ : P.right _⦋n⦌) : C.move n 1 σ = σ := by
  rw [move, C.act_one]
  rfl

/-- The action of a product on simplices. -/
theorem move_mul (n : ℕ) (g h : G) (σ : P.right _⦋n⦌) :
    C.move n (g * h) σ = C.move n g (C.move n h σ) := by
  rw [move, C.act_mul]
  rfl

/-- The action preserves the subcomplex. -/
theorem move_mem {n : ℕ} (g : G) {σ : P.right _⦋n⦌} (hσ : σ ∈ (pairSub P).obj (op ⦋n⦌)) :
    C.move n g σ ∈ (pairSub P).obj (op ⦋n⦌) := by
  obtain ⟨a, rfl⟩ := mem_pairSub.1 hσ
  refine mem_pairSub.2 ⟨(C.act g).left.app _ a, ?_⟩
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (MorphismProperty.Arrow.w (C.act g)) (op ⦋n⦌)) a

/-- The simplex of the base does not change under the action. -/
theorem proj_move (n : ℕ) (g : G) (σ : P.right _⦋n⦌) :
    C.proj.right.app (op ⦋n⦌) (C.move n g σ) = C.proj.right.app (op ⦋n⦌) σ := by
  have h := C.act_proj g
  exact congrArg (fun f : P ⟶ Q ↦ f.right.app (op ⦋n⦌) σ) h

variable (k : Type) [Field k]

/-- The cochains of a pair, as functions on the simplices that vanish on the subcomplex. -/
def values (P : SSetPair.{0}) (n : ℕ) : Submodule k (P.right _⦋n⦌ → k) where
  carrier := {φ | VanishesOn (pairSub P) φ}
  add_mem' h h' := h.add h'
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' a _ h := h.smul a

/-- The representation of `G` on the cochains. -/
def cochainRep (n : ℕ) : Representation k G (values k P n) where
  toFun g :=
    { toFun := fun φ ↦ ⟨φ.1 ∘ C.move n g⁻¹, fun σ hσ ↦ φ.2 _ (C.move_mem _ hσ)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun φ ↦ Subtype.ext (funext fun σ ↦ congrArg φ.1 (by
    rw [inv_one, C.move_one]))
  map_mul' g h := LinearMap.ext fun φ ↦ Subtype.ext (funext fun σ ↦ congrArg φ.1 (by
    rw [mul_inv_rev, C.move_mul]))

/-- The value of a translated cochain. -/
theorem cochainRep_apply (n : ℕ) (g : G) (φ : values k P n) (σ : P.right _⦋n⦌) :
    (C.cochainRep k n g φ).1 σ = φ.1 (C.move n g⁻¹ σ) := rfl

/-- The representation of `G` on the cohomology. -/
def cohomologyRep (n : ℕ) : Representation k G ((relCochains k P).homology n) where
  toFun g := (homologyMap (SSetPair.cochainComplexMap (C.act g⁻¹)) n).hom
  map_one' := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨φ, rfl⟩ := surjective_relClass x
    refine (homologyMap_relClass _ φ).trans (congrArg (relClass k P n) (Subtype.ext ?_))
    exact funext fun σ ↦ congrArg φ.1 (by
      change C.move n (1 : G)⁻¹ σ = σ
      rw [inv_one, C.move_one])
  map_mul' g h := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨φ, rfl⟩ := surjective_relClass x
    refine (homologyMap_relClass _ φ).trans ?_
    refine Eq.trans ?_ (congrArg (homologyMap (SSetPair.cochainComplexMap (C.act g⁻¹)) n)
      (homologyMap_relClass (C.act h⁻¹) φ)).symm
    refine Eq.trans ?_ (homologyMap_relClass (C.act g⁻¹) _).symm
    refine congrArg (relClass k P n) (Subtype.ext (funext fun σ ↦ congrArg φ.1 ?_))
    change C.move n (g * h)⁻¹ σ = C.move n h⁻¹ (C.move n g⁻¹ σ)
    rw [mul_inv_rev, C.move_mul]

/-- The representation on the cohomology is given by the induced maps. -/
theorem cohomologyRep_apply (n : ℕ) (g : G) (x : (relCochains k P).homology n) :
    C.cohomologyRep k n g x = homologyMap (SSetPair.cochainComplexMap (C.act g⁻¹)) n x := rfl

/-- The coboundary on cochains. -/
def cobd (P : SSetPair.{0}) (n : ℕ) : values k P n →ₗ[k] values k P (n + 1) where
  toFun φ := ⟨simplexCobd P.right n φ.1, VanishesOn.cobd φ.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- A cochain with coboundary zero is a relative cocycle. -/
theorem mem_relCocycles_of_ker {n : ℕ} (φ : LinearMap.ker (cobd k P n)) :
    φ.1.1 ∈ relCocycles k P n :=
  ⟨φ.1.2, congrArg Subtype.val (LinearMap.mem_ker.1 φ.2)⟩

/-- The class of a cochain with coboundary zero. -/
def cocycleClass (P : SSetPair.{0}) (n : ℕ) :
    LinearMap.ker (cobd k P n) →ₗ[k] (relCochains k P).homology n where
  toFun φ := relClass k P n ⟨φ.1.1, mem_relCocycles_of_ker k φ⟩
  map_add' φ ψ := map_add (relClass k P n) ⟨φ.1.1, mem_relCocycles_of_ker k φ⟩
    ⟨ψ.1.1, mem_relCocycles_of_ker k ψ⟩
  map_smul' a φ := map_smul (relClass k P n) a ⟨φ.1.1, mem_relCocycles_of_ker k φ⟩

/-- The cochains of the total space of a regular cover as a complex of representations. -/
def complexData : ComplexData N (fun n ↦ values k P n) (fun n ↦ (relCochains k P).homology n)
    (C.cochainRep k) (C.cohomologyRep k) where
  trivial n g hg := LinearMap.ext fun φ ↦ Subtype.ext (funext fun σ ↦ congrArg φ.1 (by
    rw [move, C.act_eq_id _ (N.inv_mem hg)]
    rfl))
  trivial' n g hg := by
    have h₁ : C.act g⁻¹ = C.act (1 : G)⁻¹ := by
      rw [C.act_eq_id _ (N.inv_mem hg), inv_one, C.act_one]
    refine Eq.trans ?_ (map_one (C.cohomologyRep k n))
    refine LinearMap.ext fun x ↦ ?_
    rw [cohomologyRep_apply, cohomologyRep_apply, h₁]
  d := cobd k P
  d_equivariant n g φ := Subtype.ext (simplexCobd_comp (C.act g⁻¹).right φ.1)
  d_d n φ := Subtype.ext (simplexCobd_simplexCobd φ.1)
  cls := cocycleClass k P
  cls_equivariant n g φ hφ :=
    (homologyMap_relClass (C.act g⁻¹) ⟨φ.1.1, mem_relCocycles_of_ker k φ⟩).symm
  cls_surjective n x := by
    obtain ⟨φ, rfl⟩ := surjective_relClass x
    exact ⟨⟨⟨φ.1, φ.2.1⟩, LinearMap.mem_ker.2 (Subtype.ext φ.2.2)⟩, rfl⟩
  cls_zero φ h := by
    have h₁ : φ.1.1 = 0 := (relClass_eq_zero_iff _).1 h
    exact Subtype.ext (Subtype.ext h₁)
  cls_succ n φ h := by
    obtain ⟨w, hw, h₁⟩ := (relClass_eq_zero_iff _).1 h
    exact ⟨⟨w, hw⟩, Subtype.ext h₁⟩
  cls_d n φ := (relClass_eq_zero_iff _).2 ⟨φ.1, φ.2, rfl⟩

variable [Fintype (G ⧸ N)]

/-- **The cochains of a regular cover have an endomorphism of trace one**: the restriction to a set
of representatives of the orbits of simplices. -/
theorem hasTraceOne_cochainRep (n : ℕ) : HasTraceOne N (C.cochainRep k n) := by
  classical
  choose c hc using C.surjective n
  let e : values k P n →ₗ[k] values k P n :=
    { toFun := fun φ ↦ ⟨fun σ ↦ if c (C.proj.right.app (op ⦋n⦌) σ) = σ then φ.1 σ else 0,
        fun σ hσ ↦ by
          change (if _ then φ.1 σ else 0) = 0
          split_ifs
          · exact φ.2 σ hσ
          · rfl⟩
      map_add' := fun φ ψ ↦ Subtype.ext (funext fun σ ↦ by
        change (if _ then φ.1 σ + ψ.1 σ else 0) = (if _ then _ else _) + (if _ then _ else _)
        split_ifs
        · rfl
        · exact (add_zero _).symm)
      map_smul' := fun a φ ↦ Subtype.ext (funext fun σ ↦ by
        change (if _ then a • φ.1 σ else 0) = a • (if _ then _ else _)
        split_ifs
        · rfl
        · exact (smul_zero _).symm) }
  refine ⟨e, fun φ ↦ Subtype.ext (funext fun σ ↦ ?_)⟩
  obtain ⟨g, hg⟩ := C.exists_act n (c (C.proj.right.app (op ⦋n⦌) σ)) σ (hc _)
  have h₀ : (cosetSum N (C.cochainRep k n) (C.cochainRep k n) e φ).1 σ =
      ∑ w : G ⧸ N, (C.cochainRep k n w.out (e (C.cochainRep k n w.out⁻¹ φ))).1 σ := by
    rw [cosetSum_apply, Submodule.coe_sum, Finset.sum_apply]
  have h₁ (w : G ⧸ N) : (C.cochainRep k n w.out (e (C.cochainRep k n w.out⁻¹ φ))).1 σ =
      if c (C.proj.right.app (op ⦋n⦌) σ) = C.move n w.out⁻¹ σ then φ.1 σ else 0 := by
    change (if c (C.proj.right.app (op ⦋n⦌) (C.move n w.out⁻¹ σ)) = C.move n w.out⁻¹ σ then
      φ.1 (C.move n w.out⁻¹⁻¹ (C.move n w.out⁻¹ σ)) else 0) = _
    rw [C.proj_move, ← C.move_mul, inv_mul_cancel, C.move_one]
  rw [h₀, Finset.sum_congr rfl fun w _ ↦ h₁ w, Finset.sum_eq_single (g : G ⧸ N)]
  · refine ite_eq_left ?_
    have h₂ : ((g : G ⧸ N).out⁻¹ * g) ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have h₃ : C.move n ((g : G ⧸ N).out⁻¹ * g) (c (C.proj.right.app (op ⦋n⦌) σ)) =
        c (C.proj.right.app (op ⦋n⦌) σ) := by
      rw [move, C.act_eq_id _ h₂]
      rfl
    have h₄ : C.move n g (c (C.proj.right.app (op ⦋n⦌) σ)) = σ := hg
    rw [C.move_mul, h₄] at h₃
    exact h₃.symm
  · intro w _ hw
    refine ite_eq_right fun h ↦ hw ?_
    have h₄ : C.move n g (c (C.proj.right.app (op ⦋n⦌) σ)) = σ := hg
    have h₅ : C.move n (w.out⁻¹ * g) (c (C.proj.right.app (op ⦋n⦌) σ)) =
        c (C.proj.right.app (op ⦋n⦌) σ) := by
      rw [C.move_mul, h₄, ← h]
    have h₆ : ((w.out : G) : G ⧸ N) = g := QuotientGroup.eq.2 (C.mem_of_fixed n _ _ h₅)
    rwa [QuotientGroup.out_eq'] at h₆
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-! ### The cohomology of the base -/

omit [Fintype (G ⧸ N)] in
/-- An invariant cochain of the total space is the pull-back of a cochain of the base. -/
theorem exists_descend {n : ℕ} (φ : values k P n) (hφ : ∀ g, C.cochainRep k n g φ = φ) :
    ∃ ψ : values k Q n, ψ.1 ∘ C.proj.right.app (op ⦋n⦌) = φ.1 := by
  choose c hc using C.surjective n
  have h₁ (σ : P.right _⦋n⦌) : φ.1 (c (C.proj.right.app (op ⦋n⦌) σ)) = φ.1 σ := by
    obtain ⟨g, hg⟩ := C.exists_act n σ (c (C.proj.right.app (op ⦋n⦌) σ)) (hc _).symm
    have h₂ := congrFun (congrArg Subtype.val (hφ g⁻¹)) σ
    rw [cochainRep_apply, inv_inv] at h₂
    refine Eq.trans ?_ h₂
    exact congrArg φ.1 hg.symm
  refine ⟨⟨φ.1 ∘ c, fun σ hσ ↦ φ.2 _ (C.mem_sub n _ ?_)⟩, funext h₁⟩
  rwa [hc]

omit [Field k] [Fintype (G ⧸ N)] in
/-- A function on the simplices of the base is determined by its pull-back. -/
theorem comp_proj_injective {k : Type} {n : ℕ} {ψ ψ' : Q.right _⦋n⦌ → k}
    (h : ψ ∘ C.proj.right.app (op ⦋n⦌) = ψ' ∘ C.proj.right.app (op ⦋n⦌)) : ψ = ψ' :=
  (C.surjective n).injective_comp_right h

/-- The homomorphism from the cohomology of the base to the cohomology of the total space. -/
def pull (n : ℕ) : (relCochains k Q).homology n →ₗ[k] (relCochains k P).homology n :=
  (homologyMap (SSetPair.cochainComplexMap (k := k) (M := ModuleCat.of k k) C.proj) n).hom

omit [Fintype (G ⧸ N)] in
/-- The homomorphism on the class of a cocycle. -/
theorem pull_relClass {n : ℕ} (ψ : relCocycles k Q n) :
    C.pull k n (relClass k Q n ψ) = relClass k P n ⟨_, comp_mem_relCocycles C.proj ψ.2⟩ :=
  homologyMap_relClass C.proj ψ

variable (hH : ∀ n, HasTraceOne N (C.cohomologyRep k n))

include hH

/-- **The cohomology of the base of a regular cover is mapped injectively to the cohomology of the
total space**, if the cohomology groups of the total space have endomorphisms of trace one. -/
theorem injective (n : ℕ) :
    Function.Injective (C.pull k n) := by
  refine (injective_iff_map_eq_zero (C.pull k n)).2 fun x hx ↦ ?_
  obtain ⟨ψ, rfl⟩ := surjective_relClass x
  have h₁ : relClass k P n ⟨_, comp_mem_relCocycles C.proj ψ.2⟩ = 0 :=
    (C.pull_relClass k ψ).symm.trans hx
  have h₂ := (relClass_eq_zero_iff _).1 h₁
  refine (relClass_eq_zero_iff _).2 ?_
  cases n with
  | zero => exact C.comp_proj_injective (ψ' := 0) h₂
  | succ n =>
    obtain ⟨w, hw, h₃⟩ := h₂
    let y : values k P (n + 1) := ⟨_, (comp_mem_relCocycles C.proj ψ.2).1⟩
    obtain ⟨c, hc, h₄⟩ := (C.complexData k).exists_invariant_primitive
      (C.hasTraceOne_cochainRep k) hH y
      (fun g ↦ Subtype.ext (funext fun σ ↦ congrArg ψ.1 (C.proj_move _ _ σ)))
      ⟨⟨w, hw⟩, Subtype.ext h₃⟩
    obtain ⟨w', hw'⟩ := C.exists_descend k c hc
    refine ⟨w'.1, w'.2, C.comp_proj_injective ?_⟩
    rw [← simplexCobd_comp, hw']
    exact congrArg Subtype.val h₄

/-- **The image of the cohomology of the base of a regular cover consists of the invariant
classes**, if the cohomology groups of the total space have endomorphisms of trace one. -/
theorem exists_eq_iff {n : ℕ} (v : (relCochains k P).homology n) :
    (∃ x, C.pull k n x = v) ↔
      ∀ g, C.cohomologyRep k n g v = v := by
  constructor
  · rintro ⟨x, rfl⟩ g
    obtain ⟨ψ, rfl⟩ := surjective_relClass x
    refine (congrArg _ (C.pull_relClass k ψ)).trans
      ((homologyMap_relClass (C.act g⁻¹) _).trans (Eq.trans ?_ (C.pull_relClass k ψ).symm))
    exact congrArg (relClass k P n)
      (Subtype.ext (funext fun σ ↦ congrArg ψ.1 (C.proj_move _ _ σ)))
  · intro hv
    obtain ⟨φ, hφ, h₁, h₂⟩ := (C.complexData k).exists_invariant_cocycle hH v hv
    obtain ⟨ψ, hψ⟩ := C.exists_descend k φ h₁
    have h₃ : simplexCobd Q.right n ψ.1 = 0 := by
      refine C.comp_proj_injective ?_
      rw [← simplexCobd_comp, hψ]
      exact congrArg Subtype.val (LinearMap.mem_ker.1 hφ)
    refine ⟨relClass k Q n ⟨ψ.1, ψ.2, h₃⟩, ?_⟩
    refine (C.pull_relClass k _).trans (Eq.trans ?_ h₂)
    exact congrArg (relClass k P n) (Subtype.ext hψ)

end PairCover

end TopComb.FixedPointModules
