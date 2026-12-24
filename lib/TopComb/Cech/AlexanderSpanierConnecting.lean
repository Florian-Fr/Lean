module

public import TopComb.Cech.AlexanderSpanierComparison
public import TopComb.CechBorel.Sequence
public import TopComb.CechBorel.TrivialGroupConnecting

/-!
# Čech and Alexander–Spanier cohomology: connecting maps

Let `A` be a closed subset of a topological space `X`. The connecting map
`H̄ⁿ(A; M) → H̄ⁿ⁺¹(X, A; M)` of Alexander–Spanier cohomology sends the class of a cocycle `φ` of `A`
to the class of the coboundary of any extension of `φ` to the tuples of `X`
(`TopComb.Cech.pairConnecting`, `TopComb.Cech.pairConnecting_cls_of_pull`).

* `TopComb.Cech.Represents.connecting`: if a function corresponds to a class of `Ȟⁿ_X(A; M)`, its
  coboundary corresponds to the image of the class under the connecting map;
* `TopComb.Cech.bijective_restrictTuple`: `Ȟⁿ_X(A; M) → Ȟⁿ(A; M)` is bijective for every closed
  subset `A` of a topological space;
* `TopComb.Cech.relEquivAlexanderSpanier_connecting`,
  `TopComb.Cech.relEquivAlexanderSpanier_closedConnecting`: **the comparison isomorphisms commute
  with the connecting maps**. The first statement holds for every space, with the connecting map
  defined on `Ȟⁿ_X(A; M)`; the second one is for the connecting map `Ȟⁿ(A; M) → Ȟⁿ⁺¹(X, A; M)` of
  a closed subset of a Hausdorff space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Filter Topology TopComb.CechBorel TopComb.Cech.GCovering TopComb.Cech.Dowker

namespace TopComb.Cech

universe u v

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex

section AlexanderSpanier

variable {X : Type u} [TopologicalSpace X] (R : Type v) [CommRing R]
  (A : Set X) {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}

omit [TopologicalSpace X] in
theorem pull_extendZero_val (φ : (Fin n → A) → M) :
    AlexanderSpanier.pull (Subtype.val : A → X)
      (AlexanderSpanier.extendZero (Subtype.val : A → X) φ) = φ :=
  AlexanderSpanier.pull_extendZero Subtype.val_injective φ

theorem isCocycle_coboundary (φ : (Fin n → X) → M) :
    AlexanderSpanier.IsCocycle (AlexanderSpanier.coboundary φ) := fun _ =>
  Eventually.of_forall fun _ => by rw [AlexanderSpanier.coboundary_coboundary]; rfl

variable {A} in
theorem vanishesNear_coboundary {φ : (Fin (n + 1) → X) → M}
    (h : AlexanderSpanier.IsCocycle (AlexanderSpanier.pull (Subtype.val : A → X) φ)) :
    AlexanderSpanier.VanishesNear (Subtype.val : A → X) (AlexanderSpanier.coboundary φ) :=
  fun a => h a

variable {A} in
theorem isRelCoboundary_coboundary {ψ : (Fin (n + 1) → X) → M}
    (h : AlexanderSpanier.VanishesNear (Subtype.val : A → X) ψ) :
    AlexanderSpanier.IsRelCoboundary (subspaceIncl A) (AlexanderSpanier.coboundary ψ) :=
  ⟨ψ, fun h => absurd h n.succ_ne_zero, fun _ => EventuallyEq.rfl, h⟩

variable {A} in
theorem isRelCoboundary_coboundary_extendZero {φ : (Fin (n + 1) → A) → M}
    (h : AlexanderSpanier.IsCoboundary φ) : AlexanderSpanier.IsRelCoboundary (subspaceIncl A)
      (AlexanderSpanier.coboundary (AlexanderSpanier.extendZero (Subtype.val : A → X) φ)) := by
  obtain ⟨ψ, -, h⟩ := h
  have e : AlexanderSpanier.coboundary (AlexanderSpanier.extendZero (Subtype.val : A → X) φ) =
      AlexanderSpanier.coboundary (AlexanderSpanier.extendZero (Subtype.val : A → X) φ -
        AlexanderSpanier.coboundary (AlexanderSpanier.extendZero Subtype.val ψ)) := by
    rw [AlexanderSpanier.coboundary_sub, AlexanderSpanier.coboundary_coboundary, sub_zero]
  rw [e]
  refine isRelCoboundary_coboundary fun a => ?_
  rw [AlexanderSpanier.pull_sub, ← AlexanderSpanier.coboundary_pull, pull_extendZero_val,
    pull_extendZero_val]
  filter_upwards [h a] with v hv
  rw [Pi.sub_apply, hv, sub_self]
  rfl

variable (M n) in
/-- **The connecting map of Alexander–Spanier cohomology** `H̄ⁿ(A; M) → H̄ⁿ⁺¹(X, A; M)`: the class
of a cocycle goes to the class of the coboundary of its extension by zero. -/
def pairConnecting : AlexanderSpanier.Cohomology A M R n →ₗ[R]
    AlexanderSpanier.RelCohomology M R (subspaceIncl A) (n + 1) :=
  Submodule.mapQ
    ((AlexanderSpanier.coboundaries A M R n).comap (AlexanderSpanier.cocycles A M R n).subtype)
    ((AlexanderSpanier.relCoboundaries M R (subspaceIncl A) (n + 1)).comap
      (AlexanderSpanier.relCocycles M R (subspaceIncl A) (n + 1)).subtype)
    { toFun := fun φ => ⟨AlexanderSpanier.coboundary
          (AlexanderSpanier.extendZero (Subtype.val : A → X) φ.1), isCocycle_coboundary _,
        vanishesNear_coboundary (by rw [pull_extendZero_val]; exact φ.2)⟩
      map_add' := fun φ φ' => Subtype.ext <| by
        refine (congrArg AlexanderSpanier.coboundary ?_).trans
          (AlexanderSpanier.coboundary_add _ _)
        refine Eq.trans ?_ (Function.extend_add _ φ.1 φ'.1 0 0)
        rw [add_zero]
        rfl
      map_smul' := fun s φ => Subtype.ext <| by
        refine (congrArg AlexanderSpanier.coboundary ?_).trans
          (AlexanderSpanier.coboundary_smul s _)
        refine Eq.trans ?_ (Function.extend_smul s _ φ.1 0)
        rw [smul_zero]
        rfl }
    fun φ (h : AlexanderSpanier.IsCoboundary φ.1) =>
      isRelCoboundary_coboundary_extendZero h

variable {R} in
@[simp]
theorem pairConnecting_cls (φ : (Fin (n + 1) → A) → M) (h : AlexanderSpanier.IsCocycle φ) :
    pairConnecting R A M n (AlexanderSpanier.cls R φ h) = AlexanderSpanier.relCls R
      (AlexanderSpanier.coboundary (AlexanderSpanier.extendZero (Subtype.val : A → X) φ))
        (isCocycle_coboundary _)
        (vanishesNear_coboundary (by rw [pull_extendZero_val]; exact h)) :=
  rfl

variable {R A} in
/-- **The connecting map on any extension**: if a function `Φ` of `n + 1` points of `X` restricts
to a cocycle of `A`, the connecting map sends the class of the restriction to the class of the
coboundary of `Φ`. -/
theorem pairConnecting_cls_of_pull (Φ : (Fin (n + 1) → X) → M)
    (h : AlexanderSpanier.IsCocycle (AlexanderSpanier.pull (Subtype.val : A → X) Φ)) :
    pairConnecting R A M n (AlexanderSpanier.cls R _ h) = AlexanderSpanier.relCls R
      (AlexanderSpanier.coboundary Φ) (isCocycle_coboundary _) (vanishesNear_coboundary h) := by
  rw [pairConnecting_cls, AlexanderSpanier.relCls_eq_iff, ← AlexanderSpanier.coboundary_sub]
  refine isRelCoboundary_coboundary fun a => ?_
  rw [AlexanderSpanier.pull_sub, pull_extendZero_val, sub_self]

end AlexanderSpanier

section Restriction

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] {A : Set X}
  {M : ModuleCat.{max u v} R} {n : ℕ}

/-- **The coverings of a closed subset** are refined by the traces of coverings of the space. -/
theorem exists_covering_trace (hA : IsClosed A) (𝒱 : Covering A) :
    ∃ 𝒰 : Covering X, ∀ (q : ℕ) (v : Fin (q + 1) → A), Small (memRel 𝒰 A) (Subtype.val ∘ v) →
      Small (memRel 𝒱 univ) v := by
  obtain ⟨𝒰, h⟩ := exists_covering (X := X) (fun U => ∀ (q : ℕ) (v : Fin (q + 1) → A),
    (∀ j, (v j).1 ∈ U) → Small (memRel 𝒱 univ) v) fun x => by
      by_cases hx : x ∈ A
      · obtain ⟨V, hV, hxV⟩ := 𝒱.exists_mem ⟨x, hx⟩
        obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 (𝒱.isOpen V hV)
        exact ⟨U, hU, hxV, fun q v hv => small_memRel hV hv fun _ => trivial⟩
      · exact ⟨Aᶜ, hA.isOpen_compl, hx, fun q v hv => absurd (v 0).2 (hv 0)⟩
  exact ⟨𝒰, fun q v ⟨w, hw⟩ => h _ w.1.mem q v fun j => (hw j).1⟩

/-- A tuple of points of `A` that is small in `X` comes from a tuple of `A`. -/
theorem exists_eq_val_comp {𝒰 : Covering X} {q : ℕ} {v : Fin q → X} (h : Small (memRel 𝒰 A) v) :
    ∃ v' : Fin q → A, v = Subtype.val ∘ v' :=
  let ⟨_, hw⟩ := h
  ⟨fun j => ⟨v j, (hw j).2⟩, rfl⟩

variable (A M n) in
/-- **The restriction** `Ȟⁿ_X(A; M) → Ȟⁿ(A; M)`, in the form of the Čech–Borel cohomology of the
trivial group. -/
abbrev restrictTuple : tupleCech A (∅ : Set X) M n ⟶ tupleCech (univ : Set A) ∅ M n :=
  CechBorel.cohomologyInMap (MonoidHom.id PUnit.{1}) continuous_subtype_val (fun _ _ => rfl)
    (fun x _ => x.2) (empty_subset _) (CoeffHom.id (trivialCoeff PUnit.{1} M)) n

theorem Represents.restrictTuple {x : tupleCech A (∅ : Set X) M n} {φ : (Fin (n + 1) → X) → M}
    (h : Represents (empty_subset A) x φ) :
    Represents (subset_univ ∅) ((restrictTuple A M n).hom x)
      (AlexanderSpanier.pull (Subtype.val : A → X) φ) :=
  h.comap continuous_subtype_val (fun x _ => x.2) (empty_subset _) (subset_univ ∅)

/-- **The Čech cohomology of a closed subset**: for every closed subset `A` of a topological space
the restriction `Ȟⁿ_X(A; M) → Ȟⁿ(A; M)` is bijective. -/
theorem bijective_restrictTuple (hA : IsClosed A) :
    Function.Bijective (restrictTuple A M n).hom := by
  have hemp : ∀ {Y : Type u} {r : Y → X → Prop} {q : ℕ} (ψ : (Fin (q + 1) → X) → M),
      VanishesOn r ∅ ψ := fun _ _ _ hx => absurd (hx 0) (notMem_empty _)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨φ, h⟩ := exists_represents (empty_subset A) x
    obtain ⟨𝒱, ψ, hψ₀, hψ, -⟩ := (hx ▸ h.restrictTuple).exists_eq_coboundary
    obtain ⟨𝒰, h𝒰⟩ := exists_covering_trace hA 𝒱
    refine h.eq_zero (𝒱 := 𝒰) (ψ := AlexanderSpanier.extendZero Subtype.val ψ)
      (fun hn => by rw [hψ₀ hn, AlexanderSpanier.extendZero_zero]) (fun v hv => ?_) ?_
    · obtain ⟨v, rfl⟩ := exists_eq_val_comp hv
      refine (hψ v (h𝒰 n v hv)).trans ?_
      change _ = AlexanderSpanier.pull Subtype.val (AlexanderSpanier.coboundary _) v
      rw [← AlexanderSpanier.coboundary_pull, pull_extendZero_val]
    · cases n with
      | zero =>
        intro v _ _
        rw [hψ₀ rfl, AlexanderSpanier.extendZero_zero]
        rfl
      | succ n => exact hemp _
  · obtain ⟨φ, h⟩ := exists_represents (subset_univ ∅) y
    obtain ⟨𝒱, z, -, hφ, -⟩ := id h
    obtain ⟨𝒰, h𝒰⟩ := exists_covering_trace hA 𝒱
    obtain ⟨x, hx⟩ := exists_represents_of_isCocycleOn (M := M) (empty_subset A) (𝒰 := 𝒰)
      (φ := AlexanderSpanier.extendZero Subtype.val φ) (fun v hv => by
        obtain ⟨v, rfl⟩ := exists_eq_val_comp hv
        change AlexanderSpanier.pull Subtype.val (AlexanderSpanier.coboundary _) v = 0
        rw [← AlexanderSpanier.coboundary_pull, pull_extendZero_val]
        exact hφ v (h𝒰 _ v hv)) (hemp _)
    have hx' := hx.restrictTuple
    rw [pull_extendZero_val] at hx'
    have h₀ := hx'.add (h.smul (-1 : R))
    rw [neg_one_smul, neg_one_smul, add_neg_cancel] at h₀
    refine ⟨x, ?_⟩
    rw [← sub_eq_zero, sub_eq_add_neg]
    refine h₀.eq_zero (𝒱 := 𝒱) (ψ := 0) (fun _ => rfl) (fun _ _ => ?_) fun _ _ _ => rfl
    rw [AlexanderSpanier.coboundary_zero]

end Restriction

section Connecting

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] {A : Set X}
  {M : ModuleCat.{max u v} R} {n : ℕ}

variable (A M n) in
/-- **The connecting map** `Ȟⁿ_X(A; M) → Ȟⁿ⁺¹(X, A; M)`, in the form of the Čech–Borel cohomology
of the trivial group. -/
abbrev tupleConnecting : tupleCech A (∅ : Set X) M n ⟶ tupleCech univ A M (n + 1) :=
  CechBorel.cohomologyInConnecting (trivialCoeff PUnit.{1} M) (subset_univ A) (empty_subset A)
    (smul_subset_of_subsingleton A) n

/-- **The correspondence commutes with the connecting maps**: if a function corresponds to a class
of `Ȟⁿ_X(A; M)`, its coboundary corresponds to the image of the class in `Ȟⁿ⁺¹(X, A; M)`. -/
theorem Represents.connecting {x : tupleCech A (∅ : Set X) M n} {φ : (Fin (n + 1) → X) → M}
    (h : Represents (empty_subset A) x φ) :
    Represents (subset_univ A) ((tupleConnecting A M n).hom x) (AlexanderSpanier.coboundary φ) := by
  obtain ⟨𝒰, z, rfl, hφ, hl⟩ := h
  let b : cochains (borelNerve 𝒰 univ) (borelNerve 𝒰 ∅) (trivialCoeff PUnit.{1} M) n :=
    ⟨fun w => value z.1 w.1, fun g x y h => by
      change value z.1 y.1 = _
      rw [h, show g • x.1 = x.1 from funext fun i => smul_eq_of_subsingleton g (x.1 i)]
      rfl, fun w hw => absurd (spans_borelNerve.1 hw).choose_spec.1 (notMem_empty _)⟩
  have hb : ∀ u, Spans (borelNerve 𝒰 univ) u → value b u = value z.1 u :=
    fun u hu => value_of_spans b hu
  let e : cochains (borelNerve 𝒰 univ) (borelNerve 𝒰 A) (trivialCoeff PUnit.{1} M) (n + 1) :=
    ⟨(CechBorel.coboundary _ _ _ n b).1, (CechBorel.coboundary _ _ _ n b).2.1, fun w hw => by
      rw [← value_of_spans _ w.2, value_coboundary b w.2]
      refine (AlexanderSpanier.coboundary_congr fun i => hb _ (w.2.comp _)).trans ?_
      rw [← value_coboundary z.1 hw, mem_cocycles.1 z.2, value_of_spans _ hw]
      rfl⟩
  have he : ∀ u, Spans (borelNerve 𝒰 univ) u →
      value e u = value (CechBorel.coboundary _ _ _ n b) u := fun u hu => by
    rw [value_of_spans e hu, value_of_spans _ hu]
  have hez : e ∈ cocycles (borelNerve 𝒰 univ) (borelNerve 𝒰 A) (trivialCoeff PUnit.{1} M)
      (n + 1) := by
    rw [mem_cocycles]
    refine cochains_ext fun u hu => ?_
    rw [value_coboundary e hu, AlexanderSpanier.coboundary_congr (φ := value e)
      fun i => he _ (hu.comp _), ← value_coboundary _ hu, CechBorel.coboundary_coboundary,
      value_of_spans _ hu, value_of_spans _ hu]
    rfl
  refine ⟨𝒰, ⟨e, hez⟩, ?_, fun v _ => by rw [AlexanderSpanier.coboundary_coboundary]; rfl,
    Linked.connecting (fun u x => by simp [memRel]) (isDowkerPair_borelNerve 𝒰 (subset_univ A))
      (isDowkerPair_borelNerve 𝒰 (subset_univ ∅)) hl hφ
      (fun u hu => hb u (hu.mono (borelNerve_mono 𝒰 (subset_univ A)))) he⟩
  have h₁ := tripleConnecting_cocycleClass (ρ := trivialCoeff PUnit.{1} M)
    (borelNerve_mono 𝒰 (subset_univ A)) (borelNerve_mono 𝒰 (empty_subset A))
    (fun g _ _ => spans_borelNerve_smul (smul_subset_of_subsingleton A) g) z b
    (fun w => value_of_spans z.1 w.2) ⟨e, hez⟩ fun _ => rfl
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_connecting
    (ρ := trivialCoeff PUnit.{1} M) (n := n) (subset_univ A) (empty_subset A)
      (smul_subset_of_subsingleton A) 𝒰)) (cocycleClass _ _ _ n z)
  exact (congrArg _ h₁).symm.trans h₂.symm

/-- **The comparison commutes with the connecting maps**: for every closed subset `A` of a
topological space `X` and every class `x` of `Ȟⁿ_X(A; M)`, the class of `Ȟⁿ⁺¹(X, A; M)` given by the
connecting map corresponds to the image under `H̄ⁿ(A; M) → H̄ⁿ⁺¹(X, A; M)` of the class that
corresponds to the restriction of `x`. -/
theorem relEquivAlexanderSpanier_connecting (hA : IsClosed A) (x : tupleCech A (∅ : Set X) M n) :
    relEquivAlexanderSpanier M (n + 1) hA
        ((trivialGroupIso A M (n + 1)).hom.hom ((tupleConnecting A M n).hom x)) =
      pairConnecting R A M n (equivAlexanderSpanier M n A
        ((trivialGroupIso (∅ : Set A) M n).hom.hom ((restrictTuple A M n).hom x))) := by
  obtain ⟨φ, h⟩ := exists_represents (empty_subset A) x
  refine (h.connecting.relEquivAlexanderSpanier hA).trans ?_
  refine (pairConnecting_cls_of_pull (R := R) φ h.restrictTuple.isCocycle.1).symm.trans ?_
  refine congrArg (pairConnecting R A M n) ?_
  exact (congrArg (emptyPairEquiv A R M n)
    (h.restrictTuple.relEquivAlexanderSpanier isClosed_empty)).symm

/-- **The comparison commutes with the connecting map of a closed pair**: for a closed subset `A`
of a Hausdorff space `X` the isomorphisms of Čech with Alexander–Spanier cohomology commute with
the connecting maps `Ȟⁿ(A; M) → Ȟⁿ⁺¹(X, A; M)` and `H̄ⁿ(A; M) → H̄ⁿ⁺¹(X, A; M)`. -/
theorem relEquivAlexanderSpanier_closedConnecting [T2Space X] (hA : IsClosed A)
    (y : Cech.cohomology PUnit.{1} A ∅ M n) :
    relEquivAlexanderSpanier M (n + 1) hA ((closedConnecting A M n hA).hom y) =
      pairConnecting R A M n (equivAlexanderSpanier M n A y) := by
  obtain ⟨x, rfl⟩ := (cohomologyInIsoOfClosed A M n hA).toLinearEquiv.surjective y
  have h := relEquivAlexanderSpanier_connecting hA ((inComparison M (empty_subset A) n).hom x)
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (trivialGroupIso_closedConnecting A M n hA)) x
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyInIsoOfClosed_trivialGroupIso_inv A M n hA)) x
  have h₃ : ∀ (Y : Type u) [TopologicalSpace Y] (B : Set Y) (m : ℕ)
      (c : Cech.cohomology PUnit.{1} Y B M m), (trivialGroupIso B M m).hom.hom
        ((trivialGroupIso B M m).inv.hom c) = c := fun Y _ B m c =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (trivialGroupIso B M m).inv_hom_id) c
  refine (congrArg (relEquivAlexanderSpanier M (n + 1) hA) ((congrArg
    (trivialGroupIso A M (n + 1)).hom.hom h₁).symm.trans (h₃ _ _ _ _))).symm.trans (h.trans ?_)
  exact congrArg (fun c => pairConnecting R A M n (equivAlexanderSpanier M n A c))
    ((congrArg (trivialGroupIso (∅ : Set A) M n).hom.hom h₂).symm.trans (h₃ _ _ _ _))

end Connecting

end TopComb.Cech
