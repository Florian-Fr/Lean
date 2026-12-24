module

public import TopComb.Mackey.CoefficientSystems.CoefficientHomology
public import TopComb.Mackey.CoefficientSystems.FiltrationHomology
public import TopComb.Mackey.OrdinaryTheory.AdditiveChainMaps

/-!
# Chains with coefficients and the filtration of the realization

Let `E` be an ordinary equivariant homology theory of a finite group `G`, `N` a covariant functor on
the transitive `G`-sets and `f : N(S) → E_0(S)` a natural transformation. A chain of
`C_n(X, A; N)` defines an element of `E_0` of the discrete pair of the singular `n`-simplices of
`(X, A)` (`CoefficientHom.chainClass`), which comes from a finite family `W` of simplices. For a
cycle the corresponding cell class in `E_n(F_{n+1}, F_n)` of the filtration of the realization of
`W` has a unique lift to `E_n(F_{n+1}, F_0)`, and the evaluation of simplices maps it to
`E_n(X, A)`.

* `CoefficientHom.Represents`: the relation between cycles and elements of `E_n(X, A)`;
* `CoefficientHom.exists_represents`, `CoefficientHom.Represents.eq_zero_of_boundary`: it is defined
  on all cycles and vanishes on boundaries;
* `CoefficientHom.Represents.map`, `CoefficientHom.exists_represents_bd`: naturality and
  compatibility with the connecting homomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction Opposite
open Convexity (StdSimplex)

namespace TopComb

universe u w w'

variable {G : Type u} [Group G]

open GSpacePair

/-! ### Operations on families of simplices -/

namespace SimplexFamily

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

variable (G X) in
/-- The family of all singular simplices. -/
def all : SimplexFamily G X := ⟨fun _ => univ, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- The union of two families. -/
def sup (W W' : SimplexFamily G X) : SimplexFamily G X :=
  ⟨fun n => W.simplices n ∪ W'.simplices n, fun g _ h => h.imp (W.smul_mem g) (W'.smul_mem g),
    fun θ _ h => h.imp (W.restrict_mem θ) (W'.restrict_mem θ)⟩

/-- The image of a family under a `G`-map. -/
def image (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) (W : SimplexFamily G X) :
    SimplexFamily G Y where
  simplices n := (f.comp ·) '' W.simplices n
  smul_mem g := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨g • σ, W.smul_mem g hσ, ContinuousMap.ext fun t => hf g (σ t)⟩
  restrict_mem θ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨_, W.restrict_mem θ hσ, rfl⟩

/-- The family of the faces of the simplices in the image of a `G`-map `α : S → Map(Δⁿ, X)`. -/
def generated {S : Type*} [MulAction G S] {n : ℕ} (α : S →[G] C(StdSimplex ℝ (Fin (n + 1)), X)) :
    SimplexFamily G X where
  simplices j := {τ | ∃ (s : S) (θ : Fin (j + 1) ↪o Fin (n + 1)), simplexRestrict (α s) θ = τ}
  smul_mem g := by
    rintro _ ⟨s, θ, rfl⟩
    refine ⟨g • s, θ, ?_⟩
    rw [_root_.map_smul]
    rfl
  restrict_mem θ' := by
    rintro _ ⟨s, θ, rfl⟩
    exact ⟨s, _, (simplexRestrict_restrict _ _ _).symm⟩

/-- The families with finitely many simplices in each dimension. -/
def IsFinite (W : SimplexFamily G X) : Prop := ∀ n, (W.simplices n).Finite

theorem IsFinite.sup {W W' : SimplexFamily G X} (h : W.IsFinite) (h' : W'.IsFinite) :
    (W.sup W').IsFinite := fun n => (h n).union (h' n)

theorem IsFinite.image {W : SimplexFamily G X} (h : W.IsFinite) (f : C(X, Y)) (hf) :
    (W.image f hf).IsFinite := fun n => (h n).image _

theorem isFinite_generated {S : Type*} [MulAction G S] [Finite S] {n : ℕ}
    (α : S →[G] C(StdSimplex ℝ (Fin (n + 1)), X)) : (generated α).IsFinite := fun j =>
  (Set.finite_range fun p : S × (Fin (j + 1) ↪o Fin (n + 1)) =>
    simplexRestrict (α p.1) p.2).subset fun _ ⟨s, θ, h⟩ => ⟨(s, θ), h⟩

/-- The singular simplices in the subspace of a pair. -/
def ofSub (P : GSpacePair G) : SimplexFamily G P.carrier :=
  ⟨P.simplexSub, fun g _ h => smul_mem_simplexSub g h, fun _ _ h _ => h _⟩

theorem comp_mem_ofSub {P Q : GSpacePair G} (h : P ⟶ Q) {n : ℕ} {σ : P.Simplex n}
    (hσ : σ ∈ (ofSub P).simplices n) : h.toMap.comp σ ∈ (ofSub Q).simplices n :=
  fun t => h.mapsTo ((show ∀ t, σ t ∈ P.sub from hσ) t)

theorem mem_generated {S : Type*} [MulAction G S] {n : ℕ}
    (α : S →[G] C(StdSimplex ℝ (Fin (n + 1)), X)) (s : S) : α s ∈ (generated α).simplices n :=
  ⟨s, RelEmbedding.refl _, simplexRestrict_refl _⟩

theorem ofSub_empty {P : GSpacePair G} (hP : P.sub = ∅) {n : ℕ} {σ : P.Simplex n}
    (h : σ ∈ (ofSub P).simplices n) : False :=
  notMem_empty _ (hP ▸ h (Classical.arbitrary _))

/-- The inclusion of families. -/
abbrev simplexSetIncl {W W' : SimplexFamily G X} (V : SimplexFamily G X)
    (h : ∀ n, W.simplices n ⊆ W'.simplices n) (n : ℕ) : W.simplexSet V n ⟶ W'.simplexSet V n :=
  simplexSetMap (.id X) (fun _ _ => rfl) (fun n _ hσ => h n hσ) (fun _ _ hσ => hσ) n

/-- A `G`-map to the simplices of a family. -/
def simplexSetOf (W V : SimplexFamily G X) {S : Type u} [MulAction G S] {n : ℕ}
    (α : S →[G] C(StdSimplex ℝ (Fin (n + 1)), X)) (h : ∀ s, α s ∈ W.simplices n) :
    (discrete S : GSpacePair G) ⟶ W.simplexSet V n :=
  ⟨⟨fun s => ⟨α s, h s⟩, continuous_of_discreteTopology⟩,
    fun g s => Subtype.ext (_root_.map_smul α g s), fun h => h.elim⟩

/-- The evaluation of simplices, on the filtration of the realization of a family. -/
def evalMap (P : GSpacePair G) (W : SimplexFamily G P.carrier) (k : ℕ) :
    subPair (W.level (ofSub P) k) (W.level (ofSub P) 0) ⟶ P :=
  ⟨SingularRealization.eval.comp ⟨Subtype.val, continuous_subtype_val⟩,
    fun g x => SingularRealization.eval_smul g (Subtype.val x), fun {x} hx => by
    obtain ⟨j, τ, t, hτ, h⟩ := hx
    change SingularRealization.eval x.1 ∈ P.sub
    rw [← h]
    exact (hτ.2.resolve_left (Nat.not_lt_zero j)) t⟩

end SimplexFamily

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{u, w} G) (q : ℤ)

section Four

variable {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
  {A B C D : SubMulAction G Z}

/-- For `D ⊆ C ⊆ B ⊆ A`, an element of `E_{q+1}(A, B)` whose boundary in `E_q(B, D)` comes from an
element `y` of `E_q(C, D)` is the image of an element of `E_{q+1}(A, C)` with boundary `y`. -/
theorem exists_subBd_eq (hDC : D ≤ C) (hCB : C ≤ B) (hBA : B ≤ A)
    (x : (E.h (q + 1)).obj (subPair A B)) (y : (E.h q).obj (subPair C D))
    (h : E.subBd q A B D x = E.push q (subPairIncl hCB (le_refl D)) y) :
    ∃ z : (E.h (q + 1)).obj (subPair A C),
      E.push (q + 1) (subPairIncl (le_refl A) hCB) z = x ∧ E.subBd q A C D z = y := by
  obtain ⟨z₀, hz₀⟩ := (E.exact_sub_right q hCB hBA x).1 (by
    have h1 := E.subBd_map q (.id Z) (fun _ _ => rfl) (A := A) (B := B) (C := D) (A' := A)
      (B' := B) (C' := C) (fun _ h => h) (fun _ h => h) (fun _ h => hDC h) x
    rw [h, push_push] at h1
    refine (congrArg _ (E.push_id _ x).symm).trans (h1.trans ?_)
    exact E.push_eq_zero_of_mem q _ (fun x => Subtype.property (p := (· ∈ C)) x) y)
  have h2 : E.push q (subPairIncl hCB (le_refl D)) (E.subBd q A C D z₀ - y) = 0 := by
    have h1 := E.subBd_map q (.id Z) (fun _ _ => rfl) (A := A) (B := C) (C := D) (A' := A)
      (B' := B) (C' := D) (fun _ h => h) (fun _ h => hCB h) (fun _ h => h) z₀
    rw [map_sub, ← h, ← h1, sub_eq_zero]
    exact congrArg _ hz₀
  obtain ⟨t, ht⟩ : ∃ t, E.subBd q B C D t = E.subBd q A C D z₀ - y := by
    revert h2
    generalize E.subBd q A C D z₀ - y = d
    revert d
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
    exact fun d h2 => (E.exact_sub_left r hDC hCB d).1 h2
  refine ⟨z₀ - E.push (q + 1) (subPairIncl hBA (le_refl C)) t, ?_, ?_⟩
  · rw [map_sub, hz₀, (E.exact_sub_middle q hCB hBA _).2 ⟨t, rfl⟩, sub_zero]
  · have h1 := E.subBd_map q (.id Z) (fun _ _ => rfl) (A := B) (B := C) (C := D) (A' := A)
      (B' := C) (C' := D) (fun _ h => hBA h) (fun _ h => h) (fun _ h => h) t
    rw [map_sub, h1, ht]
    refine (congrArg (E.subBd q A C D z₀ - ·) (E.push_id q _)).trans ?_
    exact sub_sub_cancel _ _

/-- The connecting homomorphisms of three subspaces and of a pair. -/
theorem push_subBd {P : GSpacePair G} (h : subPair A C ⟶ P) (e : subPair C D ⟶ (absSub G).obj P)
    (he : ∀ (x : Z) (hC : x ∈ C) (hA : x ∈ A), (e.toMap ⟨x, hC⟩).1 = h.toMap ⟨x, hA⟩)
    (y : (E.h (q + 1)).obj (subPair A C)) :
    E.push q e (E.subBd q A C D y) = E.bd q P (E.push (q + 1) h y) := by
  rw [bd_push]
  refine (E.push_push ..).trans ((E.push_push ..).trans ?_)
  refine congrArg (fun φ => E.push q φ (E.bd q _ y)) (hom_ext fun x => Subtype.ext ?_)
  exact he x.1.1 x.2 x.1.2

end Four

/-- The identification of the groups in equal degrees. -/
def degreeCast {q q' : ℤ} (h : q = q') (P : GSpacePair G) : (E.h q).obj P ≃+ (E.h q').obj P :=
  h ▸ AddEquiv.refl _

theorem degreeCast_push {q q' : ℤ} (h : q = q') {P Q : GSpacePair G} (f : P ⟶ Q)
    (x : (E.h q).obj P) : E.degreeCast h Q (E.push q f x) = E.push q' f (E.degreeCast h P x) := by
  subst h
  rfl

theorem degreeCast_bd {q q' : ℤ} (h : q = q') (h' : q + 1 = q' + 1) (P : GSpacePair G)
    (x : (E.h (q + 1)).obj P) :
    E.degreeCast h _ (E.bd q P x) = E.bd q' P (E.degreeCast h' P x) := by
  subst h
  rfl

end EquivariantHomologyTheory

open SimplexFamily EquivariantHomologyTheory

/-- **A homomorphism from a covariant functor on the transitive `G`-sets to the coefficient system**
`S ↦ E_0(S)` of an equivariant homology theory. -/
structure CoefficientHom (N : OrbitSets G ⥤ ModuleCat.{w'} ℤ)
    (E : EquivariantHomologyTheory.{u, w} G) where
  /-- The homomorphisms `N(S) → E_0(S)`. -/
  app : ∀ S : OrbitSets G, N.obj S →+ (E.h 0).obj (discrete S.obj.V)
  naturality : ∀ {S T : OrbitSets G} (f : S ⟶ T) (m : N.obj S),
    app T (N.map f m) = E.push 0 (discreteMap (BurnsideCat.toHom f.hom)) (app S m)

namespace CoefficientHom

variable {N : OrbitSets G ⥤ ModuleCat.{w'} ℤ} {E : EquivariantHomologyTheory.{u, w} G}
  (f : CoefficientHom N E) {P Q : GSpacePair G}

open CoefficientSystem

variable (P) in
/-- The element of `E_0` of the discrete pair of all singular `n`-simplices of `(X, A)` which
belongs to a chain; `α ⊗ m` is mapped to `α_* f(m)`. -/
def chainClass (n : ℕ) : ((chains N).obj P).X n →+
    (E.h 0).obj ((all G P.carrier).simplexSet (ofSub P) n) :=
  chainLift (fun S α => (E.push 0 (simplexSetOf _ _ α fun _ => trivial)).comp (f.app S))
    (fun S α h => AddMonoidHom.ext fun m => E.push_eq_zero_of_mem 0 _ h _) fun {S T} g α m => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, f.naturality, push_push]
      rfl

theorem chainClass_gen (n : ℕ) (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n) (m : N.obj S) :
    f.chainClass P n (gen N P n S α m) =
      E.push 0 (simplexSetOf _ _ α fun _ => trivial) (f.app S m) :=
  chainLift_gen _ _ _ S α m

theorem chainClass_d (n : ℕ) (z : ((chains N).obj P).X (n + 1)) :
    f.chainClass P n (((chains N).obj P).d (n + 1) n z) =
      E.simplexSetBd 0 _ _ n (f.chainClass P (n + 1) z) := by
  refine DFunLike.congr_fun (f := (f.chainClass P n).comp
    (((chains N).obj P).d (n + 1) n).hom.toAddMonoidHom)
    (g := (E.simplexSetBd 0 _ _ n).comp (f.chainClass P (n + 1))) (chain_hom_ext fun S α m => ?_) z
  refine (congrArg (f.chainClass P n) (d_gen N S α m)).trans ?_
  refine Eq.trans ?_ (congrArg (E.simplexSetBd 0 _ _ n) (f.chainClass_gen (n + 1) S α m)).symm
  rw [simplexSetBd_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, chainClass_gen, push_push]
  rfl

/-- The map of simplices induced by a map of pairs. -/
abbrev simplexSetPairMap (h : P ⟶ Q) (n : ℕ) : (all G P.carrier).simplexSet (ofSub P) n ⟶
    (all G Q.carrier).simplexSet (ofSub Q) n :=
  simplexSetMap h.toMap h.map_smul (fun _ _ _ => trivial)
    (fun _ _ hσ => comp_mem_ofSub h hσ) n

theorem chainClass_map (h : P ⟶ Q) (n : ℕ) (z : ((chains N).obj P).X n) :
    f.chainClass Q n (((chains N).map h).f n z) =
      E.push 0 (simplexSetPairMap h n) (f.chainClass P n z) := by
  refine DFunLike.congr_fun (f := (f.chainClass Q n).comp
    (((chains N).map h).f n).hom.toAddMonoidHom)
    (g := (E.push 0 (simplexSetPairMap h n)).comp (f.chainClass P n))
    (chain_hom_ext fun S α m => ?_) z
  refine (congrArg (f.chainClass Q n) (map_gen N h S α m)).trans ?_
  refine (f.chainClass_gen n S _ m).trans ?_
  refine Eq.trans ?_ (congrArg (E.push 0 _) (f.chainClass_gen n S α m)).symm
  rw [push_push]
  rfl

/-- The class of a chain comes from a finite family of simplices. -/
theorem exists_finite_support (n : ℕ) (z : ((chains N).obj P).X n) :
    ∃ W : SimplexFamily G P.carrier, W.IsFinite ∧ ∃ l, E.push 0
      (simplexSetIncl (W := W) (W' := all G P.carrier) (ofSub P) (fun _ => subset_univ _) n) l =
        f.chainClass P n z := by
  refine chain_induction (p := fun z => ∃ W : SimplexFamily G P.carrier, W.IsFinite ∧
    ∃ l, E.push 0 (simplexSetIncl (W := W) (W' := all G P.carrier) (ofSub P)
      (fun _ => subset_univ _) n) l = f.chainClass P n z) ?_ ?_ ?_ ?_ z
  · refine ⟨⟨fun _ => ∅, fun _ _ h => h, fun _ _ h => h⟩, fun _ => finite_empty, 0, ?_⟩
    rw [map_zero, map_zero]
  · rintro x y ⟨W, hW, l, hl⟩ ⟨W', hW', l', hl'⟩
    refine ⟨W.sup W', hW.sup hW',
      E.push 0 (simplexSetIncl (ofSub P) (fun _ => subset_union_left) n) l +
        E.push 0 (simplexSetIncl (ofSub P) (fun _ => subset_union_right) n) l', ?_⟩
    rw [map_add, map_add, ← hl, ← hl', push_push, push_push]
    rfl
  · rintro x ⟨W, hW, l, hl⟩
    exact ⟨W, hW, -l, by rw [map_neg, map_neg, hl]⟩
  · intro S α m
    refine ⟨generated α, isFinite_generated α,
      E.push 0 (simplexSetOf _ _ α (mem_generated α)) (f.app S m), ?_⟩
    rw [chainClass_gen, push_push]
    rfl

/-- **The relation between chains and elements of `E_n(X, A)`**: there are a finite family `W` of
simplices, an element `l ∈ E_0(W_n, V_n)` which represents the chain `z`, and a lift `x` of the
corresponding cell class to `E_n(F_{n+1}, F_0)`, such that the evaluation maps `x` to `c`. -/
def Represents (n : ℕ) (z : ((chains N).obj P).X n) (c : (E.h (simplexDegree 0 n)).obj P) : Prop :=
  ∃ (W : SimplexFamily G P.carrier) (_ : W.IsFinite) (l : (E.h 0).obj (W.simplexSet (ofSub P) n))
    (x : (E.h (simplexDegree 0 n)).obj
      (subPair (W.level (ofSub P) (n + 1)) (W.level (ofSub P) 0))),
    E.push 0 (simplexSetIncl (W' := all G P.carrier) (ofSub P) (fun _ => subset_univ _) n) l =
      f.chainClass P n z ∧
    E.push _ (subPairIncl (le_refl _) (W.filtration_mono _ n.zero_le)) x =
      E.cellClass 0 W (ofSub P) n l ∧
    E.push _ (evalMap P W (n + 1)) x = c

/-- The inclusion of the filtrations of two families. -/
theorem push_level_incl {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    {W V : SimplexFamily G X} {W' V' : SimplexFamily G Y} (h : C(X, Y))
    (hh : ∀ (g : G) x, h (g • x) = g • h x)
    (hW : ∀ n, ∀ σ ∈ W.simplices n, h.comp σ ∈ W'.simplices n)
    (hV : ∀ n, ∀ σ ∈ V.simplices n, h.comp σ ∈ V'.simplices n) (n : ℕ)
    (l : (E.h 0).obj (W.simplexSet V n))
    (x : (E.h (simplexDegree 0 n)).obj (subPair (W.level V (n + 1)) (W.level V 0)))
    (hx : E.push _ (subPairIncl (le_refl _) (W.filtration_mono _ n.zero_le)) x =
      E.cellClass 0 W V n l) :
    E.push _ (subPairIncl (le_refl _) (W'.filtration_mono V' n.zero_le))
        (E.push _ (subPairMap (SingularRealization.map h) (SimplexFamily.map_smul h hh)
          (map_mem_level h hW hV le_rfl) (map_mem_level h hW hV le_rfl)) x) =
      E.cellClass 0 W' V' n (E.push 0 (simplexSetMap h hh hW hV n) l) := by
  rw [← push_cellClass, ← hx, push_push, push_push]
  rfl

/-- **Naturality** of the relation. -/
theorem Represents.map {n : ℕ} {z : ((chains N).obj P).X n} {c} (hz : f.Represents n z c)
    (h : P ⟶ Q) :
    f.Represents n (((chains N).map h).f n z) (E.push _ h c) := by
  obtain ⟨W, hW, l, x, h1, h2, rfl⟩ := hz
  have hV : ∀ n, ∀ σ ∈ (ofSub P).simplices n, h.toMap.comp σ ∈ (ofSub Q).simplices n :=
    fun _ _ hσ => comp_mem_ofSub h hσ
  have hW' : ∀ n, ∀ σ ∈ W.simplices n, h.toMap.comp σ ∈ (W.image h.toMap h.map_smul).simplices n :=
    fun _ σ hσ => ⟨σ, hσ, rfl⟩
  refine ⟨W.image h.toMap h.map_smul, hW.image _ _,
    E.push 0 (simplexSetMap _ h.map_smul hW' hV n) l, _, ?_,
    push_level_incl h.toMap h.map_smul hW' hV n l x h2, ?_⟩
  · rw [chainClass_map, ← h1, push_push, push_push]
    rfl
  · refine E.push_comm _ _ _ _ _ (hom_ext fun y => ?_) x
    obtain ⟨y, hy⟩ := y
    exact SingularRealization.ind (p := fun y => SingularRealization.eval
      (SingularRealization.map h.toMap y) = h.toMap (SingularRealization.eval y))
        (fun _ _ _ => rfl) y

/-- The family in the relation can be enlarged. -/
theorem Represents.enlarge {n : ℕ} {W W' : SimplexFamily G P.carrier}
    (hWW' : ∀ n, W.simplices n ⊆ W'.simplices n) (l : (E.h 0).obj (W.simplexSet (ofSub P) n))
    (x : (E.h (simplexDegree 0 n)).obj
      (subPair (W.level (ofSub P) (n + 1)) (W.level (ofSub P) 0)))
    (hx : E.push _ (subPairIncl (le_refl _) (W.filtration_mono _ n.zero_le)) x =
      E.cellClass 0 W (ofSub P) n l) :
    ∃ x', E.push _ (subPairIncl (le_refl _) (W'.filtration_mono _ n.zero_le)) x' =
      E.cellClass 0 W' (ofSub P) n (E.push 0 (simplexSetIncl _ hWW' n) l) ∧
      E.push _ (evalMap P W' (n + 1)) x' = E.push _ (evalMap P W (n + 1)) x := by
  refine ⟨_, push_level_incl (.id _) (fun _ _ => rfl) (fun n _ h => hWW' n h) (fun _ _ h => h) n l
    x hx, ?_⟩
  rw [push_push]
  refine congrArg (fun φ => E.push _ φ x) (hom_ext fun y => ?_)
  obtain ⟨y, hy⟩ := y
  exact SingularRealization.ind (p := fun y => SingularRealization.eval
    (SingularRealization.map (.id _) y) = SingularRealization.eval y) (fun _ _ _ => rfl) y

theorem Represents.add {n : ℕ} {z z' : ((chains N).obj P).X n} {c c'} (h : f.Represents n z c)
    (h' : f.Represents n z' c') : f.Represents n (z + z') (c + c') := by
  obtain ⟨W, hW, l, x, h1, h2, rfl⟩ := h
  obtain ⟨W', hW', l', x', h1', h2', rfl⟩ := h'
  obtain ⟨y, hy, hy'⟩ := Represents.enlarge (W' := W.sup W') (fun _ => subset_union_left) l x h2
  obtain ⟨y', hy1, hy1'⟩ :=
    Represents.enlarge (W' := W.sup W') (fun _ => subset_union_right) l' x' h2'
  refine ⟨W.sup W', hW.sup hW',
    E.push 0 (simplexSetIncl (ofSub P) (fun _ => subset_union_left) n) l +
      E.push 0 (simplexSetIncl (ofSub P) (fun _ => subset_union_right) n) l', y + y', ?_,
    by rw [map_add, hy, hy1, ← map_add], by rw [map_add, hy', hy1']⟩
  · rw [map_add, map_add, ← h1, ← h1', push_push, push_push]
    rfl

theorem Represents.neg {n : ℕ} {z : ((chains N).obj P).X n} {c} (h : f.Represents n z c) :
    f.Represents n (-z) (-c) := by
  obtain ⟨W, hW, l, x, h1, h2, rfl⟩ := h
  exact ⟨W, hW, -l, -x, by rw [map_neg, map_neg, h1], by rw [map_neg, map_neg, h2], map_neg _ _⟩

variable (hE : E.IsOrdinary)

include hE in
theorem isConcentrated_of_isFinite {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {W : SimplexFamily G X} (hW : W.IsFinite) (V : SimplexFamily G X) :
    E.IsConcentrated W V := fun n q hq =>
  have : Finite (W.simplexSet V n).carrier := hW n
  E.subsingleton_of_finite_discrete q hE hq _

/-- The inclusions of families induce injective homomorphisms on `E_0`. -/
theorem injective_simplexSetIncl {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {W W' V : SimplexFamily G X}
    (h : ∀ n, W.simplices n ⊆ W'.simplices n) (n : ℕ) :
    Function.Injective (E.push 0 (simplexSetIncl V h n)) :=
  E.injective_push_of_discrete 0 _ (fun _ _ h =>
    Subtype.ext (congrArg (fun z : (W'.simplexSet V n).carrier => z.1) h))
    fun _ h => h

include hE in
/-- **Every cycle is related to an element of `E_n(X, A)`.** -/
theorem exists_represents (n : ℕ) (z : ((chains N).obj P).X n)
    (hz : ∀ m, ((chains N).obj P).d n m z = 0) : ∃ c, f.Represents n z c := by
  obtain ⟨W, hW, l, hl⟩ := f.exists_finite_support n z
  obtain ⟨x, hx⟩ := E.exists_lift_cellClass (isConcentrated_of_isFinite hE hW (ofSub P)) n l (by
    cases n with
    | zero => trivial
    | succ n =>
      refine injective_simplexSetIncl (W' := all G P.carrier) (fun _ => subset_univ _) n ?_
      refine (push_simplexSetBd ..).trans ?_
      rw [map_zero]
      refine (congrArg _ hl).trans ((f.chainClass_d n z).symm.trans ?_)
      rw [hz n, map_zero])
  exact ⟨_, W, hW, l, x, hl, hx, rfl⟩

include hE in
/-- **Boundaries are related to `0` only.** -/
theorem Represents.eq_zero_of_boundary {n : ℕ} (y : ((chains N).obj P).X (n + 1)) {c}
    (h : f.Represents n (((chains N).obj P).d (n + 1) n y) c) : c = 0 := by
  obtain ⟨W, hW, l, x, h1, h2, rfl⟩ := h
  obtain ⟨W', hW', l', hl'⟩ := f.exists_finite_support (n + 1) y
  obtain ⟨x', hx', he⟩ := Represents.enlarge (W' := W.sup W') (fun _ => subset_union_left) l x h2
  rw [← he]
  have h3 : E.push 0 (simplexSetIncl (W' := W.sup W') (ofSub P) (fun _ => subset_union_left) n) l =
      E.simplexSetBd 0 _ _ n (E.push 0 (simplexSetIncl (W' := W.sup W') (ofSub P)
        (fun _ => subset_union_right) (n + 1)) l') := by
    refine injective_simplexSetIncl (W' := all G P.carrier) (fun _ => subset_univ _) n ?_
    refine Eq.trans ?_ (push_simplexSetBd ..).symm
    rw [push_push, push_push]
    refine h1.trans ((f.chainClass_d n y).trans (congrArg _ hl'.symm))
  rw [h3] at hx'
  have h4 := E.push_lift_of_boundary (isConcentrated_of_isFinite hE (hW.sup hW') (ofSub P)) n _ x'
    hx'
  have h5 := congrArg (E.push _ (evalMap P (W.sup W') (n + 2))) h4
  rw [push_push, map_zero] at h5
  exact h5

/-- **The boundary of a lift**: let `W₁` and `W` be families of simplices of `A` and `X` such that
`W` contains the simplices of `W₁`, and let `l ∈ E_0(W_{n+1})` have the boundary `l₁ ∈ E_0(W₁ₙ)`. A
lift `xa` of the cell class of `l₁` is the boundary of a lift of the cell class of `l` relative
to `A`, after evaluation. -/
theorem exists_lift_bd {n : ℕ} {W₁ : SimplexFamily G ((absSub G).obj P).carrier}
    {W : SimplexFamily G ((absSpace G).obj P).carrier} {W' : SimplexFamily G P.carrier}
    (hW : E.IsConcentrated W (ofSub ((absSpace G).obj P)))
    (hιW : ∀ n, ∀ σ ∈ W₁.simplices n, P.inclMap.toMap.comp σ ∈ W.simplices n)
    (hπW : ∀ n, ∀ σ ∈ W.simplices n, P.toPairMap.toMap.comp σ ∈ W'.simplices n)
    (l₁ : (E.h 0).obj (W₁.simplexSet (ofSub ((absSub G).obj P)) n))
    (l : (E.h 0).obj (W.simplexSet (ofSub ((absSpace G).obj P)) (n + 1)))
    (hbd : E.simplexSetBd 0 W _ n l =
      E.push 0 (simplexSetMap _ P.inclMap.map_smul hιW (fun _ _ => comp_mem_ofSub P.inclMap) n) l₁)
    (xa : (E.h (simplexDegree 0 n)).obj (subPair (W₁.level (ofSub ((absSub G).obj P)) (n + 1))
      (W₁.level (ofSub ((absSub G).obj P)) 0)))
    (h2 : E.push _ (subPairIncl (le_refl _) (W₁.filtration_mono _ n.zero_le)) xa =
      E.cellClass 0 W₁ _ n l₁) :
    ∃ t : (E.h (simplexDegree 0 n + 1)).obj
        (subPair (W'.level (ofSub P) (n + 2)) (W'.level (ofSub P) 0)),
      E.push (simplexDegree 0 n + 1)
          (subPairIncl (le_refl _) (W'.filtration_mono _ (n + 1).zero_le)) t =
        E.cellClass 0 W' (ofSub P) (n + 1) (E.push 0
          (simplexSetMap _ P.toPairMap.map_smul hπW (fun _ _ => comp_mem_ofSub P.toPairMap) _) l) ∧
      E.bd (simplexDegree 0 n) P (E.push (simplexDegree 0 n + 1) (evalMap P W' (n + 2)) t) =
        E.push _ (evalMap _ W₁ (n + 1)) xa := by
  let ι := P.inclMap
  let V := ofSub ((absSpace G).obj P)
  let W₁' := W₁.image ι.toMap ι.map_smul
  have hι : ∀ n, ∀ σ ∈ W₁.simplices n, ι.toMap.comp σ ∈ W₁'.simplices n :=
    fun _ σ hσ => ⟨σ, hσ, rfl⟩
  have hιV : ∀ n, ∀ σ ∈ (ofSub ((absSub G).obj P)).simplices n, ι.toMap.comp σ ∈ V.simplices n :=
    fun _ _ => comp_mem_ofSub ι
  have hD : ∀ x, x ∉ W.level V 0 := by
    rintro _ ⟨j, τ, t, hτ, -⟩
    exact ofSub_empty rfl (hτ.2.resolve_left (Nat.not_lt_zero j))
  let C := W₁'.level V (n + 1)
  have hDC : W.level V 0 ≤ C := fun x hx => (hD x hx).elim
  have hCB : C ≤ W.level V (n + 1) := realization_mono fun _ _ hσ => ⟨by
    obtain ⟨⟨σ, hσ, rfl⟩, -⟩ := hσ
    exact hιW _ σ hσ, hσ.2⟩
  let y := E.push _ (subPairMap (SingularRealization.map ι.toMap)
    (SimplexFamily.map_smul _ ι.map_smul) (map_mem_level ι.toMap hι hιV le_rfl)
    (map_mem_level ι.toMap hιW hιV le_rfl)) xa
  obtain ⟨t, ht, ht'⟩ := E.exists_subBd_eq (simplexDegree 0 n) hDC hCB
    (W.filtration_mono V (n + 1).le_succ) (E.cellClass 0 W V (n + 1) l) y (by
      refine E.lift_cellClass_unique hW n ?_
      refine (E.subBd_map (simplexDegree 0 n) (.id _) (fun _ _ => rfl) (fun _ h => h)
        (fun _ h => h) (fun _ h => W.filtration_mono V n.zero_le h) _).symm.trans ?_
      refine (congrArg _ (E.push_id _ _)).trans ((E.subBd_cellClass 0 W V n l).trans ?_)
      rw [hbd, ← push_level_incl ι.toMap ι.map_smul hιW hιV n l₁ xa h2]
      refine congrArg _ ?_
      exact (E.push_push (simplexDegree 0 n) (subPairMap (SingularRealization.map ι.toMap)
        (SimplexFamily.map_smul _ ι.map_smul) (map_mem_level ι.toMap hι hιV le_rfl)
        (map_mem_level ι.toMap hιW hιV le_rfl)) (subPairIncl hCB (le_refl (W.level V 0))) xa).symm)
  let π := P.toPairMap
  have hπV : ∀ n, ∀ σ ∈ V.simplices n, π.toMap.comp σ ∈ (ofSub P).simplices n :=
    fun _ _ => comp_mem_ofSub π
  have hπC : ∀ x ∈ C, SingularRealization.map π.toMap x ∈ W'.level (ofSub P) 0 := by
    rintro _ ⟨j, τ, s, ⟨⟨σ, hσ, rfl⟩, -⟩, rfl⟩
    have h3 : π.toMap.comp (ι.toMap.comp σ) ∈ (ofSub P).simplices j := fun s => (σ s).2
    exact mk_mem (mem_filtration (hπW _ _ (hιW _ _ hσ)) (.inr h3)) s
  let ψ : subPair (W.level V (n + 2)) C ⟶
      subPair (W'.level (ofSub P) (n + 2)) (W'.level (ofSub P) 0) :=
    subPairMap (SingularRealization.map π.toMap) (SimplexFamily.map_smul _ π.map_smul)
      (map_mem_level π.toMap hπW hπV le_rfl) hπC
  refine ⟨E.push _ ψ t, ?_, ?_⟩
  · refine Eq.trans ?_ (push_cellClass E 0 π.toMap π.map_smul hπW hπV (n + 1) l)
    rw [← ht]
    exact E.push_comm (simplexDegree 0 n + 1) ψ
      (subPairIncl (le_refl _) (W'.filtration_mono _ (n + 1).zero_le))
      (subPairIncl (le_refl (W.level V (n + 2))) hCB)
      (subPairMap (SingularRealization.map π.toMap) (SimplexFamily.map_smul _ π.map_smul)
        (map_mem_level π.toMap hπW hπV le_rfl) (map_mem_level π.toMap hπW hπV le_rfl)) rfl t
  · rw [push_push]
    have hCP : ∀ x ∈ C, SingularRealization.eval x ∈ P.sub := by
      rintro _ ⟨j, τ, s, ⟨⟨σ, hσ, rfl⟩, -⟩, rfl⟩
      exact (σ s).2
    let e : subPair C (W.level V 0) ⟶ (absSub G).obj P :=
      ⟨⟨fun x => ⟨SingularRealization.eval x.1, hCP x.1 x.2⟩,
          (SingularRealization.eval.continuous.comp continuous_subtype_val).subtype_mk _⟩,
        fun g x => Subtype.ext (SingularRealization.eval_smul g (Subtype.val x)),
        fun {x} hx => (hD x.1 hx).elim⟩
    have he : ∀ (h : subPair (W.level V (n + 2)) C ⟶ P),
        (∀ x, h.toMap x = SingularRealization.eval x.1) →
        E.bd (simplexDegree 0 n) P (E.push (simplexDegree 0 n + 1) h t) =
          E.push _ (evalMap _ W₁ (n + 1)) xa := by
      intro h hh
      refine (E.push_subBd (simplexDegree 0 n) h e
        (fun x _ hA => (hh ⟨x, hA⟩).symm) t).symm.trans ?_
      rw [ht']
      refine (E.push_push ..).trans (congrArg (fun φ => E.push _ φ xa) (hom_ext fun x => ?_))
      obtain ⟨x, hx⟩ := x
      exact Subtype.ext (SingularRealization.ind (p := fun x => SingularRealization.eval
        (SingularRealization.map ι.toMap x) = ι.toMap (SingularRealization.eval x))
          (fun _ _ _ => rfl) x)
    refine he _ fun x => ?_
    obtain ⟨x, hx⟩ := x
    exact SingularRealization.ind (p := fun x => SingularRealization.eval
      (SingularRealization.map π.toMap x) = SingularRealization.eval x) (fun _ _ _ => rfl) x

/-- **Compatibility with the connecting homomorphisms**: let `z ∈ C_{n+1}(X, ∅)` be a chain with
boundary `a ∈ C_n(A, ∅)`, and let `a` be related to `c' ∈ E_n(A, ∅)`. Then the image of `z` in
`C_{n+1}(X, A)` is related to an element with boundary `c'`. -/
theorem exists_represents_bd {n : ℕ} (z : ((chains N).obj ((absSpace G).obj P)).X (n + 1))
    (a : ((chains N).obj ((absSub G).obj P)).X n)
    (ha : ((chains N).map P.inclMap).f n a =
      ((chains N).obj ((absSpace G).obj P)).d (n + 1) n z) {c'} (hc : f.Represents n a c')
    (hE : E.IsOrdinary) :
    ∃ c : (E.h (simplexDegree 0 n + 1)).obj P,
      f.Represents (n + 1) (((chains N).map P.toPairMap).f (n + 1) z) c ∧
        E.bd (simplexDegree 0 n) P c = c' := by
  obtain ⟨W₁, hW₁, l₁, xa, h1, h2, rfl⟩ := hc
  obtain ⟨W₂, hW₂, l₂, hl₂⟩ := f.exists_finite_support (n + 1) z
  let W := (W₁.image P.inclMap.toMap P.inclMap.map_smul).sup W₂
  have hW : W.IsFinite := (hW₁.image _ _).sup hW₂
  let l := E.push 0 (simplexSetIncl (W' := W) (ofSub ((absSpace G).obj P))
    (fun _ => subset_union_right) (n + 1)) l₂
  let W' := W.image P.toPairMap.toMap P.toPairMap.map_smul
  have hιW : ∀ n, ∀ σ ∈ W₁.simplices n, P.inclMap.toMap.comp σ ∈ W.simplices n :=
    fun n σ hσ => .inl ⟨σ, hσ, rfl⟩
  have hπW : ∀ n, ∀ σ ∈ W.simplices n, P.toPairMap.toMap.comp σ ∈ W'.simplices n :=
    fun _ σ hσ => ⟨σ, hσ, rfl⟩
  obtain ⟨t, ht, ht'⟩ := exists_lift_bd (isConcentrated_of_isFinite hE hW _) hιW hπW l₁ l (by
    refine injective_simplexSetIncl (W' := all G _) (fun _ => subset_univ _) n ?_
    refine (push_simplexSetBd ..).trans ?_
    refine (congrArg _ ((E.push_push ..).trans hl₂)).trans ((f.chainClass_d n z).symm.trans ?_)
    rw [← ha, chainClass_map, ← h1, push_push, push_push]
    rfl) xa h2
  refine ⟨_, ⟨W', hW.image _ _, _, t, ?_, ht, rfl⟩, ht'⟩
  rw [chainClass_map, ← hl₂, push_push, push_push, push_push]
  rfl

end CoefficientHom

end TopComb
