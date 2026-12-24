module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TopComb.HomPlus.SecondPageTable

/-!
# The subcomplex of the full arc pictures

For `t > 0` the functions on the arc pictures with `t` arcs form a cochain complex, and the
functions that vanish on the pictures that are not full form a subcomplex. This file proves that the
inclusion is a quasi-isomorphism.

* `JoinComplex.arcSubcomplex`: the cochain complex of the functions on the arc pictures with a
  property `P` that is preserved by enlargements, in a row `q` of the first page.
* `JoinComplex.arcRowComplex`, `JoinComplex.fullArcComplex`: the row `q` of the first page, and the
  subcomplex for the full pictures.
* `JoinComplex.quasiIso_fullArcInclusion`: the inclusion is a quasi-isomorphism for `q = t (n - 2)`,
  `t > 0`.
* `JoinComplex.nonempty_secondEntry_equiv_homology`: `E₂^{p,q}` is the cohomology of the row `q`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.3 with
  Proposition 20.12, pp. 357–358.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

section Elements

variable {m : ℕ} [NeZero m] {n : ℕ} {M : Type} [AddCommGroup M] {p t : ℕ} {b c : ArcPicture m → M}

theorem HasArcDegree.eq_zero_of_reps (hn : 3 ≤ n) (h0 : 0 < t)
    (hc : HasArcDegree m n M p (t * (n - 2)) c) (i : ArcPicture m) (hi : i.reps = ∅) : c i = 0 :=
  hc i fun h => by
    have := card_reps_eq hn h.2
    rw [hi, card_empty] at this
    omega

/-- In a row with marked arcs every cocycle is cohomologous to a cocycle that vanishes on the
pictures that are not full. -/
theorem exists_isFull_cocycle (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t)
    (hc : HasArcDegree m n M p (t * (n - 2)) c) (hd : arcD m n M c = 0) :
    ∃ b z : ArcPicture m → M, HasArcSupport m n M p (t * (n - 2)) b ∧
      HasArcDegree m n M p (t * (n - 2)) z ∧ (∀ i : ArcPicture m, ¬ i.IsFull → z i = 0) ∧
      arcD m n M z = 0 ∧ c - z = arcD m n M b := by
  obtain ⟨b, z, hb, hz, hz', hdz, h⟩ := exists_isReduced hm hn hc hd
  exact ⟨b, z, hb, hz, fun i hi => hz'.eq_zero_of_not_isFull (n := n) hm
    (by rw [hdz]; exact isReduced_zero) (hz.eq_zero_of_reps hn h0) hi, hdz, h⟩

/-- In a row with marked arcs a coboundary that vanishes on the pictures that are not full is the
coboundary of a function that vanishes on these pictures. -/
theorem exists_isFull_arcD (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t)
    (hb : HasArcSupport m n M p (t * (n - 2)) b)
    (hc : ∀ i : ArcPicture m, ¬ i.IsFull → arcD m n M b i = 0) :
    ∃ b' : ArcPicture m → M, HasArcSupport m n M p (t * (n - 2)) b' ∧
      (∀ i : ArcPicture m, ¬ i.IsFull → b' i = 0) ∧ arcD m n M b' = arcD m n M b := by
  obtain ⟨b', hb', hbr, h⟩ := exists_isReduced_arcD hm hn hb
  refine ⟨b', hb', fun i hi => ?_, h⟩
  refine eq_zero_of_not_isFull (n := n) hm (fun a ha _ => hbr a ha) (fun a ha ha' => ?_)
    (fun i hi => hb' i fun h => ?_) hi
  · rw [h]
    exact hc _ fun h => ha' (ha.pivot_up.1.1 h)
  · have := card_reps_eq hn h.2
    rw [hi, card_empty] at this
    omega

end Elements

/-! ### The complexes -/

section Complexes

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R}
  {P Q : ArcPicture m → Prop} {p q t : ℕ}

variable (m n R M) in
/-- The coboundary on the functions on the arc pictures as a linear map. -/
def arcDLinear : (ArcPicture m → M) →ₗ[R] (ArcPicture m → M) where
  toFun := arcD m n M
  map_add' := map_add _
  map_smul' := arcD_smul

/-- The property `P` of arc pictures is preserved by enlargements. -/
def IsUpClosed (P : ArcPicture m → Prop) : Prop :=
  ∀ (i j : ArcPicture m) (w : Fin m), IsEnlargement j i w → P i → P j

theorem isUpClosed_isFull : IsUpClosed (ArcPicture.IsFull (m := m)) := fun _ _ _ h => h.isFull

theorem isUpClosed_true : IsUpClosed fun _ : ArcPicture m => True := fun _ _ _ _ _ => trivial

variable (n R M P) in
/-- The functions on the arc pictures with the property `P` and of degree `(p, q)`. -/
def arcCochains (p q : ℕ) : Submodule R (ArcPicture m → M) where
  carrier := {c | HasArcDegree m n M p q c ∧ ∀ i, ¬ P i → c i = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' h h' := ⟨fun i hi => by rw [Pi.add_apply, h.1 i hi, h'.1 i hi, add_zero],
    fun i hi => by rw [Pi.add_apply, h.2 i hi, h'.2 i hi, add_zero]⟩
  smul_mem' r c h := ⟨fun i hi => by rw [Pi.smul_apply, h.1 i hi, smul_zero],
    fun i hi => by rw [Pi.smul_apply, h.2 i hi, smul_zero]⟩

theorem mem_arcCochains {c : ArcPicture m → M} : c ∈ arcCochains n R M P p q ↔
    HasArcDegree m n M p q c ∧ ∀ i, ¬ P i → c i = 0 := Iff.rfl

theorem arcD_mem_arcCochains (hP : IsUpClosed P) {c : ArcPicture m → M}
    (hc : c ∈ arcCochains n R M P p q) : arcD m n M c ∈ arcCochains n R M P (p + 1) q := by
  refine ⟨hc.1.arcD, fun j hj => ?_⟩
  rw [arcD_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : P i
  · rw [arcIncidence_eq_zero fun w hw => hj (hP i j w hw hi), zero_smul]
  · rw [hc.2 i hi, smul_zero]

variable (R M p q) in
/-- The coboundary `C^p → C^{p+1}` on the functions with the property `P`. -/
def arcCochainsD (hP : IsUpClosed P) :
    arcCochains n R M P p q →ₗ[R] arcCochains n R M P (p + 1) q :=
  (arcDLinear m n R M).restrict fun _ hc => arcD_mem_arcCochains hP hc

variable (R M q) in
/-- **The cochain complex of the functions on the arc pictures** with the property `P` in the row
`q`: in degree `p` it consists of the functions on the pictures with `p + 1` vertices and `t` arcs,
where `t (n - 2) = q`. -/
def arcSubcomplex (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of R (arcCochains n R M P p q))
    (fun p => ModuleCat.ofHom (arcCochainsD R M p q hP)) fun p => by
      ext1
      refine LinearMap.ext fun c => Subtype.ext ?_
      exact c.2.1.arcD_arcD hm hn

theorem arcSubcomplex_d (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P) (p : ℕ) :
    (arcSubcomplex (n := n) R M q hm hn hP).d p (p + 1) =
      ModuleCat.ofHom (arcCochainsD R M p q hP) :=
  CochainComplex.of_d (fun p => ModuleCat.of R (arcCochains n R M P p q))
    (fun p => ModuleCat.ofHom (arcCochainsD R M p q hP)) p

theorem arcSubcomplex_d_apply (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P)
    (c : arcCochains n R M P p q) :
    (arcSubcomplex R M q hm hn hP).d p (p + 1) c = arcCochainsD R M p q hP c := by
  rw [arcSubcomplex_d]
  rfl

/-- An element of the image of the coboundary of `C^{p-1} → C^p`. -/
theorem exists_arcSubcomplex_d_prev (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P)
    (c : arcCochains n R M P p q) :
    (∃ y, (arcSubcomplex R M q hm hn hP).d ((ComplexShape.up ℕ).prev p) p y = c) ↔
      ∃ b : ArcPicture m → M, HasArcSupport m n M p q b ∧ (∀ i, ¬ P i → b i = 0) ∧
        arcD m n M b = c := by
  rcases p with _ | p
  · constructor
    · rintro ⟨y, hy⟩
      rw [(arcSubcomplex R M q hm hn hP).shape _ _ (by simp)] at hy
      refine ⟨0, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      rw [map_zero]
      exact congrArg Subtype.val hy
    · rintro ⟨b, hb, -, h⟩
      rw [hb.eq_zero, map_zero] at h
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact Subtype.ext h
  · rw [CochainComplex.prev_nat_succ]
    constructor
    · rintro ⟨y, hy⟩
      change arcCochains n R M P p q at y
      rw [arcSubcomplex_d_apply] at hy
      exact ⟨y.1, y.2.1, y.2.2, congrArg Subtype.val hy⟩
    · rintro ⟨b, hb, hb', h⟩
      exact ⟨(⟨b, hb, hb'⟩ : arcCochains n R M P p q),
        (arcSubcomplex_d_apply hm hn hP _).trans (Subtype.ext h)⟩

variable (n R M P) in
/-- The cocycles with the property `P` of degree `(p, q)`. -/
def propCocycles (p q : ℕ) : Submodule R (ArcPicture m → M) :=
  arcCochains n R M P p q ⊓ LinearMap.ker (arcDLinear m n R M)

variable (R M p q) in
/-- The inclusion of the cocycles. -/
def propCocyclesIncl (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P) :
    propCocycles n R M P p q →ₗ[R] (arcSubcomplex R M q hm hn hP).X p :=
  Submodule.inclusion (p := propCocycles n R M P p q) (p' := arcCochains n R M P p q) inf_le_left

theorem d_propCocyclesIncl (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P)
    (c : propCocycles n R M P p q) :
    (arcSubcomplex R M q hm hn hP).d p (p + 1) (propCocyclesIncl R M p q hm hn hP c) = 0 :=
  (arcSubcomplex_d_apply hm hn hP ⟨c.1, c.2.1⟩).trans (Subtype.ext c.2.2)

variable (R M p q) in
/-- The class in the cohomology of the complex of arc pictures. -/
def arcClass (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P) :
    propCocycles n R M P p q →ₗ[R] (arcSubcomplex R M q hm hn hP).homology p :=
  (arcSubcomplex (n := n) R M q hm hn hP).moduleCatHomologyClass (CochainComplex.next _ _)
    (propCocyclesIncl R M p q hm hn hP) (d_propCocyclesIncl hm hn hP)

theorem surjective_arcClass (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P) :
    Function.Surjective (arcClass (n := n) R M p q hm hn hP) :=
  (arcSubcomplex (n := n) R M q hm hn hP).moduleCatHomologyClass_surjective
    (CochainComplex.next _ _)
    (propCocyclesIncl R M p q hm hn hP) (d_propCocyclesIncl hm hn hP) fun c hc => by
      change arcCochains n R M P p q at c
      exact ⟨⟨c.1, c.2,
        congrArg Subtype.val ((arcSubcomplex_d_apply hm hn hP c).symm.trans hc)⟩, rfl⟩

theorem arcClass_eq_zero_iff (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P)
    (c : propCocycles n R M P p q) : arcClass R M p q hm hn hP c = 0 ↔
      ∃ b : ArcPicture m → M, HasArcSupport m n M p q b ∧ (∀ i, ¬ P i → b i = 0) ∧
        arcD m n M b = c.1 :=
  ((arcSubcomplex (n := n) R M q hm hn hP).moduleCatHomologyClass_eq_zero_iff
    (CochainComplex.next _ _) (propCocyclesIncl R M p q hm hn hP) (d_propCocyclesIncl hm hn hP)
      rfl c).trans (exists_arcSubcomplex_d_prev hm hn hP ⟨c.1, c.2.1⟩)

variable (R M q) in
/-- The inclusion of the complexes for the properties `P` and `Q`. -/
def arcInclusion (hm : 3 ≤ m) (hn : 3 ≤ n) (hP : IsUpClosed P) (hQ : IsUpClosed Q)
    (h : ∀ i, P i → Q i) : arcSubcomplex (n := n) R M q hm hn hP ⟶ arcSubcomplex R M q hm hn hQ :=
  { f := fun p => ModuleCat.ofHom (Submodule.inclusion (p := arcCochains n R M P p q)
      (p' := arcCochains n R M Q p q) fun _ hc =>
        ⟨hc.1, fun i hi => hc.2 i fun h' => hi (h i h')⟩)
    comm' := by
      rintro p _ rfl
      rw [arcSubcomplex_d, arcSubcomplex_d]
      rfl }

variable (m R M q) in
/-- **The row `q` of the first page** as a complex of functions on the arc pictures. -/
abbrev arcRowComplex (hm : 3 ≤ m) (hn : 3 ≤ n) : CochainComplex (ModuleCat.{0} R) ℕ :=
  arcSubcomplex (n := n) R M q hm hn (isUpClosed_true (m := m))

variable (m R M q) in
/-- **The subcomplex of the full arc pictures** of the row `q` of the first page. -/
abbrev fullArcComplex (hm : 3 ≤ m) (hn : 3 ≤ n) : CochainComplex (ModuleCat.{0} R) ℕ :=
  arcSubcomplex (n := n) R M q hm hn (isUpClosed_isFull (m := m))

variable (m R M q) in
/-- The inclusion of the complex of the full arc pictures. -/
abbrev fullArcInclusion (hm : 3 ≤ m) (hn : 3 ≤ n) :
    fullArcComplex m R M q hm hn ⟶ arcRowComplex m R M q hm hn :=
  arcInclusion R M q hm hn _ _ fun _ _ => trivial

/-- **The first reduction**: for `t > 0` the complex of the full arc pictures with `t` arcs has the
same cohomology as the row `t (n - 2)` of the first page. -/
theorem quasiIso_fullArcInclusion (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t) :
    QuasiIso (fullArcInclusion m R M (t * (n - 2)) hm hn) := by
  refine ⟨fun p => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  let g : propCocycles n R M (ArcPicture.IsFull (m := m)) p (t * (n - 2)) →ₗ[R]
      propCocycles n R M (fun _ : ArcPicture m => True) p (t * (n - 2)) :=
    Submodule.inclusion fun _ hc => ⟨⟨hc.1.1, fun _ hi => (hi trivial).elim⟩, hc.2⟩
  have hg : ∀ c, HomologicalComplex.homologyMap (fullArcInclusion m R M (t * (n - 2)) hm hn) p
      (arcClass R M p _ hm hn isUpClosed_isFull c) = arcClass R M p _ hm hn isUpClosed_true (g c) :=
    HomologicalComplex.homologyMap_moduleCatHomologyClass (CochainComplex.next _ _)
      (propCocyclesIncl R M p _ hm hn isUpClosed_isFull) (d_propCocyclesIncl hm hn _)
      (fullArcInclusion m R M (t * (n - 2)) hm hn) (propCocyclesIncl R M p _ hm hn isUpClosed_true)
      (d_propCocyclesIncl hm hn _) g fun _ => rfl
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨c, rfl⟩ := surjective_arcClass hm hn isUpClosed_isFull y
    rw [hg, arcClass_eq_zero_iff] at hy
    obtain ⟨b, hb, -, h⟩ := hy
    have h' : arcD m n M b = c.1 := h
    obtain ⟨b', hb', hb'', h''⟩ := exists_isFull_arcD hm hn h0 hb (by
      rw [h']
      exact c.2.1.2)
    exact (arcClass_eq_zero_iff hm hn _ c).2 ⟨b', hb', hb'', h''.trans h'⟩
  · intro y
    obtain ⟨c, rfl⟩ := surjective_arcClass hm hn isUpClosed_true y
    obtain ⟨b, z, hb, hz, hz', hdz, h⟩ := exists_isFull_cocycle hm hn h0 c.2.1.1 c.2.2
    let z' : propCocycles n R M (ArcPicture.IsFull (m := m)) p (t * (n - 2)) :=
      ⟨z, ⟨hz, hz'⟩, hdz⟩
    refine ⟨arcClass R M p _ hm hn isUpClosed_isFull z', (hg z').trans ?_⟩
    refine Eq.symm (sub_eq_zero.1 ?_)
    rw [← map_sub]
    exact (arcClass_eq_zero_iff hm hn _ _).2 ⟨b, hb, fun i hi => (hi trivial).elim, h.symm⟩

/-- **The entry `E₂^{p,q}` is the cohomology of the row `q`** of the first page in degree `p`, for
the complex of the cells of `Hom₊(C_m, K_n)` with proper support. -/
theorem nonempty_secondEntry_equiv_homology (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Nonempty (secondEntry m n R M p q ≃ₗ[R] (arcRowComplex (n := n) m R M q hm hn).homology p) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_arcCocycles_secondEntry m n R M p q hm hn
  let e : propCocycles n R M (fun _ : ArcPicture m => True) p q →ₗ[R] arcCocycles m n R M p q :=
    Submodule.inclusion fun _ hc => ⟨hc.1.1, hc.2⟩
  have he : Function.Surjective e := fun c =>
    ⟨⟨c.1, ⟨c.2.1, fun _ hi => (hi trivial).elim⟩, c.2.2⟩, rfl⟩
  have hker : LinearMap.ker (Φ ∘ₗ e) =
      LinearMap.ker (arcClass (n := n) R M p q hm hn (isUpClosed_true (m := m))) := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, arcClass_eq_zero_iff]
    refine (hΦ' _).trans (exists_congr fun b => and_congr_right fun _ => ?_)
    exact ⟨fun h => ⟨fun _ hi => (hi trivial).elim, h⟩, fun h => h.2⟩
  exact ⟨((Φ ∘ₗ e).quotKerEquivOfSurjective (hΦ.comp he)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      ((arcClass (n := n) R M p q hm hn (isUpClosed_true (m := m))).quotKerEquivOfSurjective
        (surjective_arcClass hm hn isUpClosed_true)))⟩

end Complexes

end TopComb.JoinComplex
