module

public import TopComb.OrthogonalFrames.PathComponents
public import TopComb.Cohomology.Flags.RealCut
public import TopComb.Index.Use

@[expose] public section

/-!
# Heights of open pieces

Let `X` be a free `ℤ/2`-space and `HeightGE X m` the statement `w₁^m ≠ 0`.

* `TopComb.Z2.HeightGE.exists_of_open_cover`: if `X` has height at least `r m` and is covered by
  `r ≥ 1` open invariant sets, then one of them has height at least `m`.
* `TopComb.Z2.HeightGE.of_odd_map`: if `X` has height at least `m + d` and `f : X → ℝ^d` is odd,
  every open invariant set that contains the zeros of `f` has height at least `m`. This is the
  theorem of D. G. Bourgin and C.-T. Yang on zero sets, for heights and open neighbourhoods.
* `TopComb.Z2.HeightGE.slab`: a version for a product `S × Y` with a free involution on each
  factor. Let `S` have height at least `1` and `Y` height at least `k + 1`, let `h` be a function
  that is odd in `S` and even in `Y`, and `q` a function that is even in `S` and odd in `Y`. If an
  open set `P ⊆ S × Y` and its image under the involution of `S` are disjoint and contain the
  common zeros of `h` and `q`, then `P` has height at least `k` for the involution of `Y`.

The proofs use relative cup products: a class that vanishes on an open set lifts to the cohomology
of the pair, and the product of two such lifts lies in the cohomology relative to the union.
-/

noncomputable section

open Set Topology CategoryTheory MonoidalCategory

namespace TopComb.Height

open TauCeti Height.DoubleCover
open TopComb.Postnikov (pull)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The product of a class relative to `A` and a class relative to `B` is a class relative to
`A ∪ B`. -/
theorem lifts_cup {p q m : ℕ} (h : p + q = m) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    {a : H X p} {c : H X q} (ha : lifts A a) (hc : lifts B c) : lifts (A ∪ B) (cup h a c) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hc
  have hA' : IsOpen ((↑) ⁻¹' A : Set ↥(A ∪ B)) := hA.preimage continuous_subtype_val
  have hB' : IsOpen ((↑) ⁻¹' B : Set ↥(A ∪ B)) := hB.preimage continuous_subtype_val
  have H := TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of X) F (λ_ R).inv
    (λ_ R).hom A B hA' hB' p q m h x y
  exact ⟨_, H.trans (congrArg₂ (fun a b => (TopCat.of X).singularCup F (λ_ R).inv (λ_ R).hom
    p q m h a b) hx hy)⟩

/-- A class relative to the whole space is zero. -/
theorem eq_zero_of_lifts_univ {n : ℕ} {c : H X n} (h : lifts univ c) : c = 0 := by
  obtain ⟨z, hz⟩ := h
  rw [← hz]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) z

/-- The cross product of two nonzero classes with coefficients in `𝔽₂` is nonzero. -/
theorem cup_pull_fst_pull_snd_ne_zero {p q : ℕ} {a : H X p} {b : H Y q} (ha : a ≠ 0)
    (hb : b ≠ 0) : cup (rfl : p + q = p + q) (pull (ContinuousMap.fst : C(X × Y, X)) R p a)
      (pull (ContinuousMap.snd : C(X × Y, Y)) R q b) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_kronecker_ne_zero _ ha
  obtain ⟨y, hy⟩ := exists_kronecker_ne_zero _ hb
  obtain ⟨z, hz, -⟩ := TopCat.exists_singularKronecker_singularCup_detect (k := F)
    (TopCat.of X) (TopCat.of Y) (rfl : p + q = p + q) x y
  intro h0
  refine mul_ne_zero hx hy ((hz a b).symm.trans ?_)
  refine (congrArg (fun c : H (X × Y) (p + q) =>
    ((TopCat.of X ⊗ TopCat.of Y).singularKronecker F (p + q) c).hom z) h0).trans ?_
  exact (congrArg (fun c => ModuleCat.Hom.hom c z)
    (map_zero ((TopCat.of X ⊗ TopCat.of Y).singularKronecker F (p + q)))).trans rfl

/-- `w₁` pulls back to zero along a map that lifts to the double cover. -/
theorem pull_w₁_eq_zero_of_lift {W E B : Type} [TopologicalSpace W] [TopologicalSpace E]
    [TopologicalSpace B] [MulAction ℤˣ E] {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ)
    (j : C(W, B)) (s : C(W, E)) (h : ∀ w, p (s w) = j w) : pull j R 1 (w₁ hp) = 0 := by
  obtain rfl : p.comp s = j := ContinuousMap.ext h
  rw [Postnikov.pull_comp]
  have h0 : pull p R 1 (w₁ hp) = 0 := Z2.pull_w₁_eq_zero hp
  rw [h0, map_zero]

/-- **The cut lemma for one double cover.** Let `π : E → D` be an open map, `j : D → B` a map to
the base of a double cover `S → B`, and `t : E → S` a map over `j`. Let `h : E → ℝ` be a function
such that `t` is constant on the points of a fiber of `π` at which `h` is positive, and such that
each fiber with a nonzero value of `h` contains a positive one. Then `w₁(S)` pulls back to zero on
the image of `{h ≠ 0}`. -/
theorem lifts_pull_w₁ {E D S B : Type} [TopologicalSpace E] [TopologicalSpace D]
    [TopologicalSpace S] [TopologicalSpace B] [MulAction ℤˣ S] {p : C(S, B)}
    (hp : IsQuotientCoveringMap p ℤˣ) (π : C(E, D)) (hπ : IsOpenMap π) (j : C(D, B)) (t : C(E, S))
    (ht : ∀ e, p (t e) = j (π e)) {h : E → ℝ} (hh : Continuous h)
    (hpos : ∀ e, h e ≠ 0 → ∃ e', π e' = π e ∧ 0 < h e')
    (hinj : ∀ e e', π e = π e' → 0 < h e → 0 < h e' → t e = t e') :
    lifts (π '' {e | h e ≠ 0}) (pull j R 1 (w₁ hp)) := by
  refine lifts_of_pull_eq_zero _ _ ?_
  set A := π '' {e | h e ≠ 0}
  let T := {e : E // 0 < h e}
  let r : C(T, A) := ⟨fun e => ⟨π e.1, e.1, e.2.ne', rfl⟩,
    (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hr : IsOpenMap r := by
    have ho : IsOpen {e | 0 < h e} := isOpen_lt continuous_const hh
    exact (hπ.comp ho.isOpenMap_subtype_val).subtype_mk _
  have hrs : Function.Surjective r := by
    rintro ⟨_, e, he, rfl⟩
    obtain ⟨e', h1, h2⟩ := hpos e he
    exact ⟨⟨e', h2⟩, Subtype.ext h1⟩
  have hq : IsQuotientMap r := hr.isQuotientMap r.continuous hrs
  have hf : Function.FactorsThrough (t.comp (ContinuousMap.subtypeVal {e | 0 < h e})) r :=
    fun a b hab => hinj a.1 b.1 (congrArg Subtype.val hab) a.2 b.2
  refine (Postnikov.pull_comp _ _ _ _ _).symm.trans ?_
  refine pull_w₁_eq_zero_of_lift hp _ (hq.lift _ hf) fun a => ?_
  obtain ⟨e, rfl⟩ := hrs a
  rw [show hq.lift _ hf (r e) = t e.1 from DFunLike.congr_fun (hq.lift_comp _ hf) e]
  exact ht e.1

end TopComb.Height

namespace TopComb.Z2

open Height Height.DoubleCover
open TopComb.Postnikov (pull)

/-! ### Open covers and odd maps -/

section Covers

variable {X : Type} [TopologicalSpace X] [T2Space X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X]

/-- An invariant set is the preimage of its set of orbits, with the same height. -/
theorem HeightGE.of_orbitPreimage_image {U : SubMulAction ℤˣ X} {m : ℕ}
    (h : HeightGE (orbitPreimage (orbitMap X '' (U : Set X))) m) : HeightGE U m := by
  have hU (x : orbitPreimage (orbitMap X '' (U : Set X))) : x.1 ∈ U := by
    obtain ⟨y, hy, hxy⟩ := x.2
    rcases orbitMap_eq_iff.1 hxy with rfl | rfl
    · exact hy
    · exact (U.smul_mem_iff' (-1)).1 hy
  exact h.map ⟨⟨fun x => ⟨x.1, hU x⟩, continuous_subtype_val.subtype_mk _⟩, fun _ _ => rfl⟩

theorem isOpenMap_orbitMap : IsOpenMap (orbitMap X) :=
  (isQuotientCoveringMap_orbitMap (X := X)).isCoveringMap.isOpenMap

/-- **Subadditivity of the height.** If `X` is the union of the open invariant sets `U` and `V` and
has height at least `a + b`, then `U` has height at least `a` or `V` has height at least `b`. -/
theorem HeightGE.or_of_open_cover {a b : ℕ} (h : HeightGE X (a + b)) {U V : SubMulAction ℤˣ X}
    (hU : IsOpen (U : Set X)) (hV : IsOpen (V : Set X)) (hc : ∀ x, x ∈ U ∨ x ∈ V) :
    HeightGE U a ∨ HeightGE V b := by
  by_contra! hn
  have h1 := pull_subtypeVal_mono_eq_zero fun h => hn.1 (HeightGE.of_orbitPreimage_image h)
  have h2 := pull_subtypeVal_mono_eq_zero fun h => hn.2 (HeightGE.of_orbitPreimage_image h)
  have h3 := cup_eq_zero_of_cover (rfl : a + b = a + b) (isOpenMap_orbitMap _ hU)
    (isOpenMap_orbitMap _ hV) (eq_univ_of_forall fun c => by
      obtain ⟨x, rfl⟩ := (isQuotientCoveringMap_orbitMap (X := X)).surjective c
      exact (hc x).imp (mem_image_of_mem _) (mem_image_of_mem _)) _ _ h1 h2
  refine h.mono_ne_zero (cupAction_injective _ ?_)
  have h4 := congrArg cupAction h3
  rwa [cupAction_product, cupAction_mono, cupAction_mono, ← pow_add, ← cupAction_mono] at h4

/-- **Pigeonhole for heights.** If `X` has height at least `r m` and is covered by `r ≥ 1` open
invariant sets, then one of them has height at least `m`. -/
theorem HeightGE.exists_of_open_cover {m : ℕ} {r : ℕ} (hr : r ≠ 0) (h : HeightGE X (r * m))
    {U : Fin r → SubMulAction ℤˣ X} (hU : ∀ i, IsOpen (U i : Set X)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ i, HeightGE (U i) m := by
  induction r generalizing X with
  | zero => exact absurd rfl hr
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 (x : X) : x ∈ U 0 := by
        obtain ⟨i, hi⟩ := hc x
        rwa [show (0 : Fin (0 + 1)) = i from Fin.ext (by omega)]
      let f : EquivariantMap ℤˣ X (U 0) :=
        ⟨⟨fun x => ⟨x, h0 x⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl⟩
      exact ⟨0, (h.mono (by omega)).map f⟩
    let V : SubMulAction ℤˣ X := ⟨{x | ∃ i : Fin r, x ∈ U i.succ},
      fun g x ⟨i, hi⟩ => ⟨i, (U i.succ).smul_mem g hi⟩⟩
    have hV : IsOpen (V : Set X) := by
      rw [show (V : Set X) = ⋃ i : Fin r, (U i.succ : Set X) by
        ext x; exact mem_iUnion.symm]
      exact isOpen_iUnion fun i => hU _
    rw [show (r + 1) * m = m + r * m by ring] at h
    rcases h.or_of_open_cover (hU 0) hV (fun x => by
      obtain ⟨i, hi⟩ := hc x
      induction i using Fin.cases with
      | zero => exact Or.inl hi
      | succ i => exact Or.inr ⟨i, hi⟩) with h | h
    · exact ⟨0, h⟩
    · let W (i : Fin r) : SubMulAction ℤˣ V :=
        ⟨{x | x.1 ∈ U i.succ}, fun g _ hx => (U i.succ).smul_mem g hx⟩
      obtain ⟨i, hi⟩ := ih hr.ne' h (U := W)
        (fun i => (hU i.succ).preimage continuous_subtype_val) fun x => x.2
      exact ⟨i.succ, hi.map ⟨⟨fun x => ⟨x.1.1, x.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun _ _ => rfl⟩⟩

/-- **Zero sets of odd maps** (D. G. Bourgin, C.-T. Yang). If `X` has height at least `m + d` and
`f : X → ℝ^d` is continuous and odd, then every open invariant set that contains the zeros of `f`
has height at least `m`. -/
theorem HeightGE.of_odd_map {m d : ℕ} (h : HeightGE X (m + d)) {f : X → Fin d → ℝ}
    (hf : Continuous f) (hodd : ∀ x, f ((-1 : ℤˣ) • x) = -f x) {U : SubMulAction ℤˣ X}
    (hU : IsOpen (U : Set X)) (hz : ∀ x, f x = 0 → x ∈ U) : HeightGE U m := by
  let V : SubMulAction ℤˣ X := ⟨{x | f x ≠ 0}, fun g x hx => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rwa [one_smul]
    · exact fun h => hx (neg_eq_zero.1 ((hodd x).symm.trans h))⟩
  have hV : IsOpen (V : Set X) := isOpen_ne_fun hf continuous_const
  refine (h.or_of_open_cover hU hV fun x => ?_).resolve_right fun h => ?_
  · exact (em (f x = 0)).imp (hz x) id
  · obtain ⟨x, hx⟩ := h.exists_zero (f := fun x : V => f x) (hf.comp continuous_subtype_val)
      fun x => hodd x
    exact x.2 hx

end Covers

/-! ### Slabs in a product -/

section Slab

variable {S Y : Type} [TopologicalSpace S] [T2Space S] [MulAction ℤˣ S] [ContinuousConstSMul ℤˣ S]
  [IsCancelSMul ℤˣ S] [TopologicalSpace Y] [T2Space Y] [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ Y]
  [IsCancelSMul ℤˣ Y]

/-- A subset of `S × Y` that is invariant under the involution of `Y`, with this involution. -/
def Slab (P : Set (S × Y)) (_ : ∀ (g : ℤˣ) s y, (s, y) ∈ P → (s, g • y) ∈ P) : Type := P

namespace Slab

variable {P : Set (S × Y)} {hP : ∀ (g : ℤˣ) s y, (s, y) ∈ P → (s, g • y) ∈ P}

instance : TopologicalSpace (Slab P hP) := inferInstanceAs (TopologicalSpace P)
instance : T2Space (Slab P hP) := inferInstanceAs (T2Space P)

/-- The inclusion of a slab. -/
def val : C(Slab P hP, S × Y) := ⟨fun z => (Subtype.val z : S × Y), continuous_subtype_val⟩

omit [T2Space S] [MulAction ℤˣ S] [ContinuousConstSMul ℤˣ S] [IsCancelSMul ℤˣ S] [T2Space Y]
  [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y] in
theorem val_mem (z : Slab P hP) : z.val ∈ P := Subtype.property (z : P)

omit [T2Space S] [MulAction ℤˣ S] [ContinuousConstSMul ℤˣ S] [IsCancelSMul ℤˣ S] [T2Space Y]
  [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y] in
theorem val_injective : Function.Injective (val : Slab P hP → S × Y) := Subtype.val_injective

instance : MulAction ℤˣ (Slab P hP) where
  smul g z := ⟨(z.val.1, g • z.val.2), hP g _ _ z.val_mem⟩
  one_smul _ := val_injective (Prod.ext rfl (one_smul _ _))
  mul_smul _ _ _ := val_injective (Prod.ext rfl (mul_smul _ _ _))

omit [T2Space S] [MulAction ℤˣ S] [ContinuousConstSMul ℤˣ S] [IsCancelSMul ℤˣ S] [T2Space Y]
  [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y] in
@[simp] theorem val_smul (g : ℤˣ) (z : Slab P hP) : (g • z).val = (z.val.1, g • z.val.2) := rfl

instance : ContinuousConstSMul ℤˣ (Slab P hP) :=
  ⟨fun g => (((continuous_fst.comp val.continuous).prodMk
    ((continuous_const_smul g).comp (continuous_snd.comp val.continuous)))).subtype_mk _⟩

instance : IsCancelSMul ℤˣ (Slab P hP) where
  right_cancel' g h z hgh := IsCancelSMul.right_cancel g h z.val.2
    (congrArg (fun z : Slab P hP => z.val.2) hgh)

end Slab

/-- **The height of a slab.** Let `S` and `Y` be free `ℤ/2`-spaces of heights at least `1` and
`k + 1`, let `h : S × Y → ℝ` be odd in `S` and even in `Y`, and `q : S × Y → ℝ` even in `S` and odd
in `Y`. Let `P ⊆ S × Y` be open and invariant under the involution of `Y`, disjoint from its image
under the involution of `S`, and suppose that each common zero of `h` and `q` lies in `P` or in
this image. Then `P` has height at least `k`. -/
theorem HeightGE.slab {k : ℕ} (hS : HeightGE S 1) (hY : HeightGE Y (k + 1)) {h q : S × Y → ℝ}
    (hh : Continuous h) (hq : Continuous q) (hhS : ∀ s y, h ((-1 : ℤˣ) • s, y) = -h (s, y))
    (hhY : ∀ s y, h (s, (-1 : ℤˣ) • y) = h (s, y)) (hqS : ∀ s y, q ((-1 : ℤˣ) • s, y) = q (s, y))
    (hqY : ∀ s y, q (s, (-1 : ℤˣ) • y) = -q (s, y)) {P : Set (S × Y)} (hPo : IsOpen P)
    (hP : ∀ (g : ℤˣ) s y, (s, y) ∈ P → (s, g • y) ∈ P)
    (hPS : ∀ s y, (s, y) ∈ P → ((-1 : ℤˣ) • s, y) ∉ P)
    (hz : ∀ s y, h (s, y) = 0 → q (s, y) = 0 → (s, y) ∈ P ∨ ((-1 : ℤˣ) • s, y) ∈ P) :
    HeightGE (Slab P hP) k := by
  by_contra hk
  have cS := isQuotientCoveringMap_orbitMap (X := S)
  have cY := isQuotientCoveringMap_orbitMap (X := Y)
  let π : C(S × Y, Orbits S × Orbits Y) := (orbitMap S).prodMap (orbitMap Y)
  have hπ : IsOpenMap π := isOpenMap_orbitMap.prodMap isOpenMap_orbitMap
  have hπs : Function.Surjective π := cS.surjective.prodMap cY.surjective
  have hπe {z z' : S × Y} : π z = π z' ↔ (z.1 = z'.1 ∨ z.1 = (-1 : ℤˣ) • z'.1) ∧
      (z.2 = z'.2 ∨ z.2 = (-1 : ℤˣ) • z'.2) := by
    rw [← orbitMap_eq_iff, ← orbitMap_eq_iff]
    exact Prod.ext_iff
  have hneg {Z : Type} [MulAction ℤˣ Z] (z : Z) : (-1 : ℤˣ) • (-1 : ℤˣ) • z = z := by
    rw [smul_smul, show (-1 : ℤˣ) * -1 = 1 from rfl, one_smul]
  -- The class `w₁(S)` vanishes where `h ≠ 0`, the class `w₁(Y)` where `q ≠ 0`.
  have h1 : lifts (π '' {z | h z ≠ 0}) (pull ContinuousMap.fst R 1 (w₁ cS)) := by
    refine lifts_pull_w₁ cS π hπ _ ContinuousMap.fst (fun _ => rfl) hh ?_ ?_
    · rintro ⟨s, y⟩ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨((-1 : ℤˣ) • s, y), hπe.2 ⟨Or.inr rfl, Or.inl rfl⟩, by rw [hhS]; linarith⟩
      · exact ⟨(s, y), rfl, hgt⟩
    · rintro ⟨s, y⟩ ⟨s', y'⟩ he hp hp'
      obtain ⟨h1 | h1, h2⟩ := hπe.1 he
      · exact h1
      · exfalso
        change s = _ at h1
        change y = _ ∨ y = _ at h2
        rcases h2 with rfl | rfl
        · rw [h1, hhS] at hp; linarith
        · rw [h1, hhS, hhY] at hp; linarith
  have h2 : lifts (π '' {z | q z ≠ 0}) (pull ContinuousMap.snd R 1 (w₁ cY)) := by
    refine lifts_pull_w₁ cY π hπ _ ContinuousMap.snd (fun _ => rfl) hq ?_ ?_
    · rintro ⟨s, y⟩ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(s, (-1 : ℤˣ) • y), hπe.2 ⟨Or.inl rfl, Or.inr rfl⟩, by rw [hqY]; linarith⟩
      · exact ⟨(s, y), rfl, hgt⟩
    · rintro ⟨s, y⟩ ⟨s', y'⟩ he hp hp'
      obtain ⟨h1, h2 | h2⟩ := hπe.1 he
      · exact h2
      · exfalso
        change y = _ at h2
        change s = _ ∨ s = _ at h1
        rcases h1 with rfl | rfl
        · rw [h2, hqY] at hp; linarith
        · rw [h2, hqY, hqS] at hp; linarith
  -- The class `w₁(Y)^k` vanishes on the image of `P`.
  have h3 : lifts (π '' P) (pull ContinuousMap.snd R k (Height.mono (w₁ cY) k)) := by
    refine lifts_of_pull_eq_zero _ _ ?_
    refine (Postnikov.pull_comp _ _ _ _ _).symm.trans ?_
    let r : C(Slab P hP, π '' P) := ⟨fun z => ⟨π z.val, z.val, z.val_mem, rfl⟩,
      (π.continuous.comp Slab.val.continuous).subtype_mk _⟩
    refine pull_mono_eq_zero cY (q := r) (isQuotientCoveringMap_of_isOpenMap r.continuous
      ((hπ.comp hPo.isOpenMap_subtype_val).subtype_mk _) ?_ fun z z' => ?_)
      (ContinuousMap.snd.comp Slab.val) _ (fun _ => rfl) (fun _ => rfl) hk
    · rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    · refine Subtype.ext_iff.trans (hπe.trans ⟨?_, ?_⟩)
      · rintro ⟨h1 | h1, h2⟩
        · exact h2.imp (fun h2 => Slab.val_injective (Prod.ext h1 h2))
            fun h2 => Slab.val_injective (Prod.ext h1 h2)
        · exfalso
          have hz : ((-1 : ℤˣ) • z'.val.1, z.val.2) ∈ P := by
            rw [← h1]; exact z.val_mem
          have hz' : ((-1 : ℤˣ) • z'.val.1, z'.val.2) ∈ P := by
            rcases h2 with h2 | h2
            · rwa [h2] at hz
            · have := hP (-1) _ _ hz
              rwa [h2, hneg] at this
          exact hPS _ _ z'.val_mem hz'
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inl rfl, Or.inr rfl⟩
  -- The three open sets cover, so the product of the classes is zero.
  have h4 := lifts_cup (rfl : 1 + (1 + k) = 1 + (1 + k))
    (hπ _ (isOpen_ne_fun hh continuous_const))
    ((hπ _ (isOpen_ne_fun hq continuous_const)).union (hπ _ hPo)) h1
    (lifts_cup rfl (hπ _ (isOpen_ne_fun hq continuous_const)) (hπ _ hPo) h2 h3)
  rw [show π '' {z | h z ≠ 0} ∪ (π '' {z | q z ≠ 0} ∪ π '' P) = univ from ?_] at h4
  · have hS1 : w₁ cS ≠ 0 := by
      have := hS.mono_ne_zero
      intro h0
      apply this
      change power _ 0 = 0
      exact h0
    have hY1 := hY.mono_ne_zero
    refine cup_pull_fst_pull_snd_ne_zero hS1 (a := w₁ cS) (b := Height.mono (w₁ cY) (1 + k))
      (by rwa [Nat.add_comm 1 k]) ?_
    rw [← eq_zero_of_lifts_univ h4]
    congr 1
    apply cupAction_injective
    rw [cupAction_product, pull_mono, pull_mono, cupAction_mono, cupAction_mono, pow_add, pow_one]
  · refine eq_univ_of_forall fun c => ?_
    obtain ⟨⟨s, y⟩, rfl⟩ := hπs c
    by_cases hh0 : h (s, y) = 0
    · by_cases hq0 : q (s, y) = 0
      · refine Or.inr (Or.inr ?_)
        rcases hz s y hh0 hq0 with h | h
        · exact mem_image_of_mem _ h
        · exact ⟨_, h, hπe.2 ⟨Or.inr rfl, Or.inl rfl⟩⟩
      · exact Or.inr (Or.inl (mem_image_of_mem _ hq0))
    · exact Or.inl (mem_image_of_mem _ hh0)

end Slab

end TopComb.Z2
