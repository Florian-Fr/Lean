module

public import TopComb.Mackey.CoefficientSystems.CharacterDual
public import TopComb.Mackey.OrdinaryTheory.OrbitPairs

/-!
# The cocycles of the classes of an additive ordinary cohomology theory

Let `E` be an additive ordinary equivariant cohomology theory. An element `x ∈ E^n(X, A)` is
represented by a cochain `c ∈ E^0(S_n(X), S_n(A))`, `S_n` the discrete `G`-spaces of singular
`n`-simplices, if the pullback of `x` under the evaluation of simplices and the class of `c` agree
in `E^n(F_{n+1}, F_0)` for the filtration of the realization of all singular simplices
(`EquivariantCohomologyTheory.IsRepresented`).

* `exists_isRepresented`, `IsRepresented.cobd_eq_zero`, `IsRepresented.eq_cobd`: every element is
  represented by a cochain; the representing cochains are cocycles; those of `0` are coboundaries;
* `IsRepresented.pull`, `exists_isRepresented_cobd`: naturality and compatibility with the
  connecting homomorphisms.

The statements are derived from those on homology theories with the character dual.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction Opposite

namespace TopComb

universe u w w'

variable {G : Type u} [Group G]

open GSpacePair SimplexFamily

/-! ### Discrete pairs -/

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{u, w} G) (q : ℤ)

/-- A map of discrete pairs which is bijective outside the subspaces induces a surjective
homomorphism. -/
theorem surjective_push_of_discrete {P Q : GSpacePair G}
    [DiscreteTopology Q.carrier] (f : P ⟶ Q) (hf : Function.Injective f.toMap)
    (hsurj : ∀ y ∉ Q.sub, ∃ x, f.toMap x = y) : Function.Surjective (E.push q f) := by
  let Y := {x : P.carrier // f.toMap x ∉ Q.sub}
  let _ : MulAction G Y :=
    { smul := fun g x => ⟨g • x.1, fun h => x.2 (by
        rw [f.map_smul] at h
        simpa using Q.smul_mem g⁻¹ h)⟩
      one_smul := fun x => Subtype.ext (one_smul G x.1)
      mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1) }
  let j : (discrete Y : GSpacePair G) ⟶ P :=
    ⟨⟨Subtype.val, continuous_of_discreteTopology⟩, fun _ _ => rfl, fun h => h.elim⟩
  have h : Function.Bijective (E.push q (j ≫ f)) := E.excisiveMaps.of_discrete (j ≫ f)
    (fun x hx => absurd hx x.2) (fun _ _ _ h => Subtype.ext (hf h)) (fun y hy => by
      obtain ⟨x, rfl⟩ := hsurj y hy
      exact ⟨⟨x, hy⟩, rfl⟩) q
  intro y
  obtain ⟨x, rfl⟩ := h.2 y
  exact ⟨E.push q j x, E.push_push ..⟩

variable (P : GSpacePair G)

/-- **Exactness** of the sequence `E_q(S_n(A)) → E_q(S_n(X)) → E_q(S_n(X), S_n(A))` for the
discrete `G`-spaces of singular simplices. -/
theorem exists_push_simplexSet (n : ℕ)
    (χ : (E.h q).obj ((all G ((absSpace G).obj P).carrier).simplexSet (ofSub _) n))
    (h : E.push q (CoefficientHom.simplexSetPairMap P.toPairMap n) χ = 0) :
    ∃ a, E.push q (CoefficientHom.simplexSetPairMap P.inclMap n) a = χ := by
  let R := (all G P.carrier).simplexSet (ofSub P) n
  have : DiscreteTopology ((absSpace G).obj R).carrier :=
    inferInstanceAs (DiscreteTopology R.carrier)
  have : DiscreteTopology ((absSub G).obj R).carrier := inferInstanceAs (DiscreteTopology R.sub)
  let i : (all G ((absSpace G).obj P).carrier).simplexSet (ofSub _) n ≅ (absSpace G).obj R :=
    isoOfDiscrete (Equiv.refl R.carrier) (fun _ _ => rfl) fun x =>
      ⟨fun hx => (ofSub_empty (P := (absSpace G).obj P) rfl hx).elim, fun hx => hx.elim⟩
  let k : (absSub G).obj R ⟶ (all G ((absSub G).obj P).carrier).simplexSet (ofSub _) n :=
    ⟨⟨fun σ => ⟨⟨fun z => ⟨σ.1.1 z, σ.2 z⟩, σ.1.1.continuous.subtype_mk _⟩, trivial⟩,
      continuous_of_discreteTopology⟩, fun _ _ => rfl, fun h => h.elim⟩
  obtain ⟨y, hy⟩ := (E.ex_space q R (E.push q i.hom χ)).1 ((E.push_push ..).trans h)
  refine ⟨E.push q k y, (E.push_push ..).trans ?_⟩
  refine Eq.trans ?_ (E.push_inv_hom q i χ)
  exact (E.push_push q ((subToSpace G).app R) i.inv y).symm.trans (congrArg _ hy)

theorem injective_push_simplexSet (n : ℕ) :
    Function.Injective (E.push q (CoefficientHom.simplexSetPairMap P.inclMap n)) := by
  refine E.injective_push_of_discrete q (CoefficientHom.simplexSetPairMap P.inclMap n)
    (fun σ τ h => ?_) fun σ h => (ofSub_empty (P := (absSpace G).obj P) rfl h).elim
  refine Subtype.ext (ContinuousMap.ext fun t => Subtype.ext ?_)
  exact DFunLike.congr_fun (congrArg (fun z : ((all G ((absSpace G).obj P).carrier).simplexSet
    (ofSub _) n).carrier => z.1) h) t

section Boundaries

variable {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
  {A B C D : SubMulAction G Z}

/-- The boundary in `E_q(B, C)` of an element of `E_{q+1}(A, B)` vanishes if the element comes from
`E_{q+1}(A, D)`, `D ⊆ C`. -/
theorem subBd_push_eq_zero (hA : A ≤ A) (hBD : D ≤ B) (hCD : D ≤ C)
    (x : (E.h (q + 1)).obj (subPair A D)) :
    E.subBd q A B C (E.push (q + 1) (subPairIncl hA hBD) x) = 0 := by
  have := E.subsingleton_h_of_sub_eq_univ q (P := subPair D D) (eq_univ_of_forall fun x => x.2)
  refine (E.subBd_map q (.id _) (fun _ _ => rfl) (fun _ h => hA h) (fun _ h => hBD h)
    (fun _ h => hCD h) (C := D) x).trans ?_
  rw [Subsingleton.elim (E.subBd q A D D x) 0, map_zero]

theorem subBd_subBd (hDC : D ≤ C) (x : (E.h (q + 1 + 1)).obj (subPair A B)) :
    E.subBd q B C D (E.subBd (q + 1) A B C x) = 0 := by
  have h := E.subBd_map (q + 1) (.id _) (fun _ _ => rfl) (fun _ h => h) (fun _ h => h)
    (fun _ h => hDC h) (A := A) (B := B) (C := D) (A' := A) (B' := B) (C' := C) x
  refine (congrArg _ ((congrArg _ (E.push_id _ x)).symm.trans h)).trans ?_
  exact E.subBd_push_eq_zero q (le_refl _) hDC (le_refl _) _

end Boundaries

/-- The boundary of simplices has square zero. -/
theorem simplexSetBd_simplexSetBd {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (W V : SimplexFamily G X) (n : ℕ)
    (m : (E.h q).obj (W.simplexSet V (n + 1 + 1))) :
    E.simplexSetBd q W V n (E.simplexSetBd q W V (n + 1) m) = 0 := by
  refine (E.cellClass q W V n).injective ?_
  rw [← subBd_cellClass, ← subBd_cellClass, map_zero]
  exact E.subBd_subBd (simplexDegree q n) (W.filtration_mono V n.le_succ) _

end EquivariantHomologyTheory

namespace EquivariantCohomologyTheory

variable (E : EquivariantCohomologyTheory.{u, w} G) (q : ℤ)

/-- **The dimension axiom for discrete pairs** and additive theories. -/
theorem subsingleton_of_discrete (hE : E.IsOrdinary) (hA : E.IsAdditive) (hq : q ≠ 0)
    (P : GSpacePair G) [DiscreteTopology P.carrier] : Subsingleton ((E.h q).obj (op P)) := by
  let Y := {x : P.carrier // x ∉ P.sub}
  let _ : MulAction G Y :=
    { smul := fun g x => ⟨g • x.1, fun h => x.2 (by simpa using P.smul_mem g⁻¹ h)⟩
      one_smul := fun x => Subtype.ext (one_smul G x.1)
      mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1) }
  let R : orbitRel.Quotient G Y → GSpacePair G := fun o => discrete (orbit G o.out)
  have hR : ∀ o, DiscreteTopology (R o).carrier := fun _ => ⟨rfl⟩
  let f : sigma R ⟶ P :=
    ⟨⟨fun x => (show orbit G x.1.out from x.2).1.1, continuous_of_discreteTopology⟩,
      fun _ _ => rfl, fun h => h.elim⟩
  have hf : Function.Bijective (E.pull q f) := by
    refine E.excisiveMaps.of_discrete f (fun x hx => absurd hx (show orbit G x.1.out from x.2).1.2)
      ?_ ?_ q
    · rintro ⟨o, x⟩ ⟨o', x'⟩ - h
      have h1 : (show orbit G o.out from x).1 = (show orbit G o'.out from x').1 := Subtype.ext h
      have h2 : o = o' := by
        rw [← o.out_eq, ← o'.out_eq]
        exact (Quotient.sound (show orbit G o.out from x).2).symm.trans
          ((congrArg (Quotient.mk _) h1).trans (Quotient.sound (show orbit G o'.out from x').2))
      subst h2
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext h1))
    · intro y hy
      refine ⟨⟨Quotient.mk _ ⟨y, hy⟩, ⟨⟨y, hy⟩, ?_⟩⟩, rfl⟩
      exact (orbitRel G Y).symm (Quotient.mk_out (s := orbitRel G Y) ⟨y, hy⟩)
  have hR' : ∀ o, Subsingleton ((E.h q).obj (op (R o))) := fun o => by
    have := hE q (stabilizer G o.out) hq
    exact (E.excisiveMaps.of_iso
      (EquivariantHomologyTheory.orbitDiscreteIso Y o.out) q).1.subsingleton
  have := (hA q R).1.subsingleton
  exact hf.1.subsingleton

/-- A map into the subspace induces zero. -/
theorem pull_eq_zero_of_mem {P Q : GSpacePair G} (f : P ⟶ Q) (h : ∀ x, f.toMap x ∈ Q.sub)
    (x : (E.h q).obj (op Q)) : E.pull q f x = 0 :=
  E.ev_ext q fun χ => by
    rw [← ev_push, E.characterDual.push_eq_zero_of_mem q f h, map_zero, map_zero]
    rfl

section Naturality

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {W V : SimplexFamily G X} {W' V' : SimplexFamily G Y} (f : C(X, Y))
  (hf : ∀ (g : G) x, f (g • x) = g • f x)
  (hW : ∀ n, ∀ σ ∈ W.simplices n, f.comp σ ∈ W'.simplices n)
  (hV : ∀ n, ∀ σ ∈ V.simplices n, f.comp σ ∈ V'.simplices n) (n : ℕ)

theorem pull_cellClass (c : (E.h q).obj (op (W'.simplexSet V' n))) :
    E.pull _ (subPairMap (SingularRealization.map f) (SimplexFamily.map_smul f hf)
        (map_mem_level f hW hV le_rfl) (map_mem_level f hW hV le_rfl)) (E.cellClass q W' V' n c) =
      E.cellClass q W V n (E.pull q (simplexSetMap f hf hW hV n) c) :=
  E.ev_ext _ fun χ => by
    obtain ⟨χ, rfl⟩ := (E.characterDual.cellClass q W V n).surjective χ
    rw [← ev_push, E.characterDual.push_cellClass, ev_cellClass, ev_cellClass, ev_push]

theorem pull_simplexSetCobd (c : (E.h q).obj (op (W'.simplexSet V' n))) :
    E.pull q (simplexSetMap f hf hW hV (n + 1)) (E.simplexSetCobd q W' V' n c) =
      E.simplexSetCobd q W V n (E.pull q (simplexSetMap f hf hW hV n) c) :=
  E.ev_ext _ fun χ => by
    rw [← ev_push, ← ev_simplexSetBd, ← E.characterDual.push_simplexSetBd, ev_push,
      ev_simplexSetBd]

end Naturality

variable {P Q : GSpacePair G}

/-- **The relation between the elements of `E^n(X, A)` and the cochains**: the pullback of `x` under
the evaluation of simplices is the class of the cochain `c ∈ E^0(S_n(X), S_n(A))`. -/
def IsRepresented (n : ℕ) (x : (E.h (simplexDegree 0 n)).obj (op P))
    (c : (E.h 0).obj (op ((all G P.carrier).simplexSet (ofSub P) n))) : Prop :=
  E.pull _ (evalMap P (all G P.carrier) (n + 1)) x =
    E.pull _ (subPairIncl (le_refl _) ((all G P.carrier).filtration_mono _ n.zero_le))
      (E.cellClass 0 _ _ n c)

variable {E}

theorem IsRepresented.add {n : ℕ} {x x' : (E.h (simplexDegree 0 n)).obj (op P)} {c c'}
    (h : E.IsRepresented n x c) (h' : E.IsRepresented n x' c') :
    E.IsRepresented n (x + x') (c + c') := by
  unfold IsRepresented at *
  rw [map_add, map_add, map_add, h, h']

theorem IsRepresented.neg {n : ℕ} {x : (E.h (simplexDegree 0 n)).obj (op P)} {c}
    (h : E.IsRepresented n x c) : E.IsRepresented n (-x) (-c) := by
  unfold IsRepresented at *
  rw [map_neg, map_neg, map_neg, h]

/-- **Naturality** of the relation. -/
theorem IsRepresented.pull {n : ℕ} {x : (E.h (simplexDegree 0 n)).obj (op Q)} {c}
    (hc : E.IsRepresented n x c) (h : P ⟶ Q) : E.IsRepresented n (E.pull _ h x)
      (E.pull 0 (CoefficientHom.simplexSetPairMap h n) c) := by
  have hW : ∀ n, ∀ σ ∈ (all G P.carrier).simplices n,
    h.toMap.comp σ ∈ (all G Q.carrier).simplices n := fun _ _ _ => trivial
  have hV : ∀ n, ∀ σ ∈ (ofSub P).simplices n, h.toMap.comp σ ∈ (ofSub Q).simplices n :=
    fun _ _ => comp_mem_ofSub h
  have h1 := congrArg (E.pull _ (subPairMap (SingularRealization.map h.toMap)
    (SimplexFamily.map_smul _ h.map_smul) (map_mem_level h.toMap hW hV (le_refl (n + 1)))
    (map_mem_level h.toMap hW hV (le_refl 0)))) hc
  have h2 := congrArg (E.pull _ (subPairIncl (le_refl _)
    ((all G P.carrier).filtration_mono (ofSub P) n.zero_le)))
    (E.pull_cellClass 0 h.toMap h.map_smul hW hV n c)
  rw [pull_pull, pull_pull] at h1
  rw [pull_pull] at h2
  refine Eq.trans ?_ (h1.trans h2)
  rw [pull_pull]
  refine congrArg (fun φ => E.pull _ φ x) (hom_ext fun y => ?_)
  obtain ⟨y, hy⟩ := y
  exact (SingularRealization.ind (p := fun y => SingularRealization.eval
    (SingularRealization.map h.toMap y) = h.toMap (SingularRealization.eval y))
      (fun _ _ _ => rfl) y).symm

variable (hE : E.IsOrdinary) (hA : E.IsAdditive)

include hE hA

theorem isConcentrated_characterDual (P : GSpacePair G) :
    E.characterDual.IsConcentrated (all G P.carrier) (ofSub P) := fun n q hq =>
  E.subsingleton_characterDual q
    (E.subsingleton_of_discrete q hE hA hq ((all G P.carrier).simplexSet (ofSub P) n))

/-- **Every element of `E^n(X, A)` is represented by a cochain.** -/
theorem exists_isRepresented (n : ℕ) (x : (E.h (simplexDegree 0 n)).obj (op P)) :
    ∃ c, E.IsRepresented n x c := by
  have h1 := E.characterDual.lift_cellClass_unique (isConcentrated_characterDual hE hA P) n
  obtain ⟨y, hy⟩ := surjective_of_injective_characterMap
    (E.pull (simplexDegree 0 n) (subPairIncl (le_refl _)
      ((all G P.carrier).filtration_mono (ofSub P) n.zero_le))) h1
    (E.pull _ (evalMap P (all G P.carrier) (n + 1)) x)
  obtain ⟨c, rfl⟩ := (E.cellClass 0 _ _ n).surjective y
  exact ⟨c, hy.symm⟩

omit hE hA in
/-- **The representing cochains are cocycles.** -/
theorem IsRepresented.cobd_eq_zero {n : ℕ} {x : (E.h (simplexDegree 0 n)).obj (op P)} {c}
    (hc : E.IsRepresented n x c) : E.simplexSetCobd 0 _ _ n c = 0 := by
  let W := all G P.carrier
  let V := ofSub P
  let D := E.characterDual
  let r := simplexDegree 0 n
  refine E.ev_ext 0 fun χ => ?_
  rw [← ev_simplexSetBd, ← ev_cellClass, ← EquivariantHomologyTheory.subBd_cellClass]
  have h1 : D.subBd r _ _ (W.level V n) (D.cellClass 0 W V (n + 1) χ) =
      D.push r (subPairIncl (le_refl _) (W.filtration_mono V n.zero_le))
        (D.subBd r _ _ (W.level V 0) (D.cellClass 0 W V (n + 1) χ)) := by
    refine Eq.trans ?_ (D.subBd_map r (.id _) (fun _ _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ h => W.filtration_mono V n.zero_le h) _)
    exact (congrArg _ (D.push_id _ _)).symm
  refine (congrArg (E.ev r (E.cellClass 0 W V n c)) h1).trans ?_
  refine (E.ev_push r _ _ _).trans ((congrArg (E.ev r · _) hc.symm).trans ?_)
  refine (E.ev_push r _ _ _).symm.trans ?_
  have h2 : D.push r (evalMap P W (n + 1))
      (D.subBd r _ _ (W.level V 0) (D.cellClass 0 W V (n + 1) χ)) =
      D.push r (evalMap P W (n + 2)) (D.push r (subPairIncl
        (W.filtration_mono V (n + 1).le_succ) (le_refl _))
          (D.subBd r _ _ (W.level V 0) (D.cellClass 0 W V (n + 1) χ))) := by
    rw [EquivariantHomologyTheory.push_push]
    rfl
  have h3 : D.push r (subPairIncl (W.filtration_mono V (n + 1).le_succ) (le_refl _))
      (D.subBd r _ _ (W.level V 0) (D.cellClass 0 W V (n + 1) χ)) = 0 := by
    generalize D.cellClass 0 W V (n + 1) χ = y
    revert y
    change ∀ y : (D.h (r + 1)).obj _, _
    generalize r = r
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
    exact fun y => (D.exact_sub_left r (W.filtration_mono V (n + 1).zero_le)
      (W.filtration_mono V (n + 1).le_succ) _).2 ⟨y, rfl⟩
  refine (congrArg (E.ev r x) (h2.trans ((congrArg _ h3).trans (map_zero _)))).trans ?_
  rw [map_zero, map_zero]
  rfl

/-- **The cochains representing `0` vanish in degree `0`.** -/
theorem IsRepresented.eq_zero {c} (hc : E.IsRepresented (P := P) 0 0 c) : c = 0 := by
  refine E.ev_ext 0 fun χ => ?_
  obtain ⟨ξ, hξ⟩ := E.characterDual.exists_lift_cellClass
    (isConcentrated_characterDual hE hA P) 0 χ trivial
  rw [← ev_cellClass]
  refine (congrArg (E.ev _ _) hξ.symm).trans ((E.ev_push _ _ _ _).trans ?_)
  refine (congrArg (E.ev _ · ξ) (hc.symm.trans (map_zero _))).trans ?_
  rw [map_zero, map_zero]
  rfl

/-- **The cochains representing `0` are coboundaries.** -/
theorem IsRepresented.eq_cobd {n : ℕ} {c} (hc : E.IsRepresented (P := P) (n + 1) 0 c) :
    ∃ b, E.simplexSetCobd 0 _ _ n b = c := by
  refine E.mem_of_forall_ev 0 (E.simplexSetCobd 0 _ _ n).range c fun χ hχ => ?_
  obtain ⟨ξ, hξ⟩ := E.characterDual.exists_lift_cellClass
    (isConcentrated_characterDual hE hA P) (n + 1) χ (E.dual_ext 0 fun b => by
      rw [ev_simplexSetBd, hχ _ ⟨b, rfl⟩, map_zero])
  rw [← ev_cellClass]
  refine (congrArg (E.ev _ _) hξ.symm).trans ((E.ev_push _ _ _ _).trans ?_)
  refine (congrArg (E.ev _ · ξ) (hc.symm.trans (map_zero _))).trans ?_
  rw [map_zero]
  rfl

omit hE hA in
/-- The restriction of cochains to the subspace is surjective. -/
theorem surjective_pull_simplexSet (P : GSpacePair G) (n : ℕ) : Function.Surjective
    (E.pull 0 (CoefficientHom.simplexSetPairMap P.inclMap n)) := by
  refine surjective_of_injective_characterMap
    (E.pull 0 (CoefficientHom.simplexSetPairMap P.inclMap n)) ?_
  exact E.characterDual.injective_push_simplexSet 0 P n

omit hE hA in
/-- A cochain of `X` which vanishes on `A` comes from a cochain of the pair. -/
theorem exists_pull_simplexSet (P : GSpacePair G) (n : ℕ)
    (c : (E.h 0).obj (op ((all G ((absSpace G).obj P).carrier).simplexSet (ofSub _) n)))
    (h : E.pull 0 (CoefficientHom.simplexSetPairMap P.inclMap n) c = 0) :
    ∃ b, E.pull 0 (CoefficientHom.simplexSetPairMap P.toPairMap n) b = c := by
  refine E.mem_of_forall_ev 0 (E.pull 0 (CoefficientHom.simplexSetPairMap P.toPairMap n)).range c
    fun χ hχ => ?_
  obtain ⟨a, rfl⟩ := E.characterDual.exists_push_simplexSet 0 P n χ
    (E.dual_ext 0 fun b => (hχ _ ⟨b, rfl⟩).trans rfl)
  rw [ev_push, h, map_zero]
  rfl

/-- **Compatibility with the connecting homomorphisms**: let `x ∈ E^n(A, ∅)` be represented by the
restriction of a cochain `c` of `X`, and let the coboundary of `c` come from the cochain `b` of
the pair. Then `δx ∈ E^{n+1}(X, A)` is represented by `b`. -/
theorem IsRepresented.cobd {n : ℕ} {x : (E.h (simplexDegree 0 n)).obj (op ((absSub G).obj P))}
    {c : (E.h 0).obj (op ((all G ((absSpace G).obj P).carrier).simplexSet (ofSub _) n))}
    (hx : E.IsRepresented n x (E.pull 0 (CoefficientHom.simplexSetPairMap P.inclMap n) c))
    {b : (E.h 0).obj (op ((all G P.carrier).simplexSet (ofSub P) (n + 1)))}
    (hb : E.pull 0 (CoefficientHom.simplexSetPairMap P.toPairMap (n + 1)) b =
      E.simplexSetCobd 0 _ _ n c) :
    E.IsRepresented (n + 1) (E.cobd (simplexDegree 0 n) P x) b := by
  let D := E.characterDual
  let W := all G P.carrier
  let V := ofSub P
  let r := simplexDegree 0 n
  have hP := isConcentrated_characterDual hE hA P
  refine E.ev_ext _ fun ξ => ?_
  obtain ⟨χ, hχ⟩ := (D.cellClass 0 W V (n + 1)).surjective
    (D.push (r + 1) (subPairIncl (le_refl _) (W.filtration_mono V (n + 1).zero_le)) ξ)
  have hd : D.simplexSetBd 0 W V n χ = 0 := by
    refine (D.cellClass 0 W V n).injective ?_
    rw [← EquivariantHomologyTheory.subBd_cellClass, hχ, map_zero]
    exact D.subBd_push_eq_zero r (le_refl _) _ (W.filtration_mono V n.zero_le) ξ
  obtain ⟨χ', hχ'⟩ := D.surjective_push_of_discrete 0
    (CoefficientHom.simplexSetPairMap P.toPairMap (n + 1)) (fun _ _ h => h)
    (fun y _ => ⟨y, rfl⟩) χ
  obtain ⟨a, ha⟩ := D.exists_push_simplexSet 0 P n (D.simplexSetBd 0 _ _ n χ') (by
    refine (D.push_simplexSetBd 0 P.toPairMap.toMap P.toPairMap.map_smul (fun _ _ _ => trivial)
      (fun _ _ => comp_mem_ofSub P.toPairMap) n χ').trans ?_
    exact (congrArg _ hχ').trans hd)
  have hac : D.IsSimplexCycle _ _ n a := by
    cases n with
    | zero => trivial
    | succ n =>
      refine D.injective_push_simplexSet 0 P n ?_
      refine (D.push_simplexSetBd 0 P.inclMap.toMap P.inclMap.map_smul (fun _ _ _ => trivial)
        (fun _ _ => comp_mem_ofSub P.inclMap) n a).trans ?_
      refine (congrArg _ ha).trans ((D.simplexSetBd_simplexSetBd 0 _ _ n χ').trans ?_)
      exact (map_zero _).symm
  obtain ⟨ξa, hξa⟩ := D.exists_lift_cellClass
    (isConcentrated_characterDual hE hA ((absSub G).obj P)) n a hac
  obtain ⟨t, ht, ht'⟩ := CoefficientHom.exists_lift_bd (E := D) (P := P) (W' := W)
    (isConcentrated_characterDual hE hA ((absSpace G).obj P)) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) a χ' ha.symm ξa hξa
  have h1 : t = ξ := by
    refine D.lift_cellClass_unique hP (n + 1) (ht.trans (Eq.trans ?_ hχ))
    exact congrArg (D.cellClass 0 W V (n + 1)) hχ'
  subst h1
  have h2 : E.ev (r + 1) (E.pull (r + 1) (evalMap P W (n + 2)) (E.cobd r P x)) t =
      E.ev 0 (E.pull 0 (CoefficientHom.simplexSetPairMap P.inclMap n) c) a := by
    refine (congrArg (E.ev r x) ht').trans ((E.ev_push r _ _ _).trans ?_)
    refine (congrArg (E.ev r · ξa) hx).trans ((E.ev_push r _ _ _).symm.trans ?_)
    exact (congrArg (E.ev r _) hξa).trans (E.ev_cellClass 0 _ _ n a _)
  refine h2.trans ?_
  rw [← ev_push]
  refine (congrArg (E.ev 0 c) ha).trans ((E.ev_simplexSetBd 0 _ _ n χ' c).trans ?_)
  rw [← hb, ← ev_push]
  refine (congrArg (E.ev 0 b) hχ').trans ((E.ev_cellClass 0 W V (n + 1) χ b).symm.trans ?_)
  exact congrArg (E.ev (r + 1) (E.cellClass 0 W V (n + 1) b)) hχ

end EquivariantCohomologyTheory

end TopComb
