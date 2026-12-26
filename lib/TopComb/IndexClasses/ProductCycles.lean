module

public import TopComb.IndexClasses.CharClasses

@[expose] public section

/-!
# Products of cycles

The product of a cycle `c : X → Th(ξ)` and a cycle `c' : X' → Th(ξ')` is a cycle
`X × X' → Th(ξ × ξ')` whose zero set is the product of the zero sets
(`TopComb.IndexClasses.IsSmash`).

* `TopComb.IndexClasses.OrBundle.idx_eq_mul`: the index of the product is the product of the
  indices;
* `TopComb.IndexClasses.OrBundle.lam_crossCup`: the functional of the product is the product of the
  functionals.
-/

noncomputable section

open Set Function Topology Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism
open scoped ContDiff

namespace TopComb.IndexClasses

/-! ### Products of Gysin homomorphisms -/

section Gysin

variable {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] {A : Set W} {A' : Set W'}
  {B : Set (W × W')} {p q n p' q' n' i j m : ℕ}

omit [TopologicalSpace W] [TopologicalSpace W'] in
theorem mem_or_mem_of_iff (hB : ∀ z, z ∈ B ↔ z.1 ∈ A ∧ z.2 ∈ A') (z : W × W') (hz : z ∈ Bᶜ) :
    z.1 ∈ Aᶜ ∨ z.2 ∈ A'ᶜ := by
  by_contra h
  simp only [mem_compl_iff, not_or, not_not] at h
  exact hz ((hB z).2 h)

/-- The projection of the product set to the product of the sets. -/
def splitSet (hB : ∀ z, z ∈ B ↔ z.1 ∈ A ∧ z.2 ∈ A') : C(B, A × A') :=
  ⟨fun z ↦ (⟨z.1.1, ((hB z).1 z.2).1⟩, ⟨z.1.2, ((hB z).1 z.2).2⟩), by fun_prop⟩

/-- **The Gysin homomorphism of a product**: `(x × x')_! = x_! × x'_!`, for a class `U'` of even
degree. -/
theorem isGysin_cross {h : p + q = n} {h' : p' + q' = n'} {U : PairH ℝ W Aᶜ q}
    {U' : PairH ℝ W' A'ᶜ q'} {x : AbsH ℝ A p} {x' : AbsH ℝ A' p'} {y : PairH ℝ W Aᶜ n}
    {y' : PairH ℝ W' A'ᶜ n'} (H : IsGysin h U x y) (H' : IsGysin h' U' x' y') (hq : Even q)
    (hA : IsOpen Aᶜ) (hA' : IsOpen A'ᶜ) (hB : ∀ z, z ∈ B ↔ z.1 ∈ A ∧ z.2 ∈ A')
    (hi : p + p' = i) (hj : q + q' = j) (hm : n + n' = m) (hm' : i + j = m) :
    IsGysin hm' (cross (Z := Bᶜ) hA hA' (mem_or_mem_of_iff hB) hj U U')
      (absPull (splitSet hB) i (crossCup hi x x'))
      (cross (Z := Bᶜ) hA hA' (mem_or_mem_of_iff hB) hm y y') := by
  obtain ⟨E, hE, hAE, c, rfl, hc⟩ := H
  obtain ⟨E', hE', hAE', c', rfl, hc'⟩ := H'
  let π : C((E ×ˢ E' : Set (W × W')), E × E') :=
    ⟨fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩), by fun_prop⟩
  let Z : Set (E × E') := {z | z.1.1 ∉ A ∨ z.2.1 ∉ A'}
  have hπ : MapsTo π {z | z.1 ∉ B} Z := fun z hz ↦ mem_or_mem_of_iff hB z.1 hz
  have o : IsOpen {z : E | z.1 ∉ A} := hA.preimage continuous_subtype_val
  have o' : IsOpen {z : E' | z.1 ∉ A'} := hA'.preimage continuous_subtype_val
  have key {a b s : ℕ} (hs : a + b = s) (v : PairH ℝ W Aᶜ a) (v' : PairH ℝ W' A'ᶜ b) :
      res (E ×ˢ E') s (IndexClasses.cross (Z := Bᶜ) hA hA' (mem_or_mem_of_iff hB) hs v v') =
        pairPull π hπ s (IndexClasses.cross (Z := Z) o o' (fun _ hz ↦ hz) hs (res E a v)
          (res E' b v')) := by
    have h₁ : MapsTo (Prod.map Subtype.val Subtype.val : E × E' → W × W') Z Bᶜ :=
      fun z hz hz' ↦ hz.elim (fun h ↦ h ((hB _).1 hz').1) fun h ↦ h ((hB _).1 hz').2
    have h₂ := pairPull_cross hA hA' (mem_or_mem_of_iff hB) o o' (Z' := Z) (fun _ hz ↦ hz) hs
      ((inclMap E).prodMap (inclMap E')) h₁ (inclMap E) (inclMap E') (fun _ ↦ rfl)
      (mapsTo_res A E) (mapsTo_res A' E') v v'
    exact ((congrArg (pairPull π hπ s) h₂.symm).trans (pairPull_pairPull _ _ _ _ _ _)).symm
  refine ⟨E ×ˢ E', hE.prod hE', fun z hz ↦ ⟨hAE ((hB z).1 hz).1, hAE' ((hB z).1 hz).2⟩,
    absPull π i (crossCup hi c c'), ?_, ?_⟩
  · rw [absPull_absPull, crossCup_apply, crossCup_apply]
    have hcup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
        (a : AbsH ℝ Y p) (b : AbsH ℝ Y p') : absPull f i (cohomologyCup hi a b) =
          cohomologyCup hi (absPull f p a) (absPull f p' b) :=
      cohomologyMap_cup (TopCat.ofHom f) hi a b
    rw [hcup, hcup]
    simp only [absPull_absPull]
    rfl
  · rw [key, key, hc, hc', cupRel, cupRel, cross_cupPull o o' _ h h' hm hi hj hm', 
      Even.neg_one_pow (hq.mul_right _), one_zsmul, pairPull_cupPull]
    exact cupPull_comp (ContinuousMap.id _) π hm' _ _

end Gysin

/-! ### The product of two maps to Thom spaces -/

section Smash

variable {X X' K K' E E' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [TopologicalSpace K] [TopologicalSpace K'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {P : C(K, E →L[ℝ] E)}
  {P' : C(K', E' →L[ℝ] E')}

/-- **The product** `c₂ : X × X' → Th(ξ × ξ')` of the maps `c : X → Th(ξ)` and `c' : X' → Th(ξ')`:
the value at `(x, x')` has the components `c(x)` and `c'(x')`, and it is `∞` if one of them is `∞`.
-/
structure IsSmash (c₂ : C(X × X', ThomSpace (prodProj P P'))) (c : C(X, ThomSpace P))
    (c' : C(X', ThomSpace P')) : Prop where
  mem_iff : ∀ z, z ∈ finiteSet c₂ ↔ z.1 ∈ finiteSet c ∧ z.2 ∈ finiteSet c'
  fst_eq : ∀ (z : finiteSet c₂) (h : z.1.1 ∈ finiteSet c),
    splitFst P P' (finiteMap c₂ z) = finiteMap c ⟨z.1.1, h⟩
  snd_eq : ∀ (z : finiteSet c₂) (h : z.1.2 ∈ finiteSet c'),
    splitSnd P P' (finiteMap c₂ z) = finiteMap c' ⟨z.1.2, h⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ X'] in
/-- The product exists. -/
theorem exists_isSmash (c : C(X, ThomSpace P)) (c' : C(X', ThomSpace P')) :
    ∃ c₂ : C(X × X', ThomSpace (prodProj P P')), IsSmash c₂ c c' := by
  let D : Set (X × X') := finiteSet c ×ˢ finiteSet c'
  let f : C(D, Tot P) := (finiteMap c).comp ⟨fun z ↦ ⟨z.1.1, z.2.1⟩, by fun_prop⟩
  let f' : C(D, Tot P') := (finiteMap c').comp ⟨fun z ↦ ⟨z.1.2, z.2.2⟩, by fun_prop⟩
  let u : C(D, Tot (prodProj P P')) := ⟨fun z ↦ .of ((f z).pt, (f' z).pt) ((f z).vec, (f' z).vec)
    (Prod.ext (f z).apply_vec (f' z).apply_vec), Tot.continuous_iff.2
      ⟨(Tot.continuous_pt.comp f.continuous).prodMk (Tot.continuous_pt.comp f'.continuous),
        (Tot.continuous_vec.comp f.continuous).prodMk (Tot.continuous_vec.comp f'.continuous)⟩⟩
  obtain ⟨c₂, h, h'⟩ := ThomSpace.exists_extension ((isOpen_finiteSet c).prod (isOpen_finiteSet c'))
    u fun R ↦ by
      convert ((isClosed_vec_le c R).preimage (continuous_fst (Y := X'))).inter
        ((isClosed_vec_le c' R).preimage (continuous_snd (X := X))) using 1
      ext z
      have h₁ (hz : z ∈ D) : ‖(u ⟨z, hz⟩).vec‖ = max ‖(c z.1).vec‖ ‖(c' z.2).vec‖ := by
        rw [← ThomSpace.vec_toTot _ hz.1, ← ThomSpace.vec_toTot _ hz.2]
        rfl
      constructor
      · rintro ⟨hz, hz'⟩
        rw [h₁ hz, max_le_iff] at hz'
        exact ⟨⟨hz.1, hz'.1⟩, hz.2, hz'.2⟩
      · rintro ⟨⟨hz, h₂⟩, hz', h₃⟩
        exact ⟨⟨hz, hz'⟩, (h₁ ⟨hz, hz'⟩).trans_le (max_le h₂ h₃)⟩
  have h₁ (z) : z ∈ finiteSet c₂ ↔ z ∈ D := by
    refine ⟨fun hz ↦ ?_, fun hz h₂ ↦ ThomSpace.coe_ne_infty _ ((h ⟨z, hz⟩).symm.trans h₂)⟩
    by_contra h₂
    exact hz (h' z h₂)
  have h₂ (z : finiteSet c₂) : finiteMap c₂ z = u ⟨z, (h₁ z).1 z.2⟩ :=
    ThomSpace.coe_injective ((coe_finiteMap c₂ z).trans (h ⟨z, (h₁ z).1 z.2⟩))
  exact ⟨c₂, h₁, fun z _ ↦ by rw [h₂]; rfl, fun z _ ↦ by rw [h₂]; rfl⟩

namespace IsSmash

variable {c₂ : C(X × X', ThomSpace (prodProj P P'))} {c : C(X, ThomSpace P)}
  {c' : C(X', ThomSpace P')} (H : IsSmash c₂ c c')

include H

omit [NormedSpace ℝ X] [NormedSpace ℝ X'] in
theorem vec_eq {z : X × X'} (hz : z ∈ finiteSet c₂) :
    (c₂ z).vec = ((c z.1).vec, (c' z.2).vec) := by
  obtain ⟨h, h'⟩ := (H.mem_iff z).1 hz
  rw [← ThomSpace.vec_toTot _ hz, ← ThomSpace.vec_toTot _ h, ← ThomSpace.vec_toTot _ h']
  exact Prod.ext (congrArg Tot.vec (H.fst_eq ⟨z, hz⟩ h)) (congrArg Tot.vec (H.snd_eq ⟨z, hz⟩ h'))

omit [NormedSpace ℝ X] [NormedSpace ℝ X'] in
theorem proj_eq {z : X × X'} (hz : z ∈ finiteSet c₂) :
    (c₂ z).proj = (c z.1).proj.prodMap (c' z.2).proj := by
  obtain ⟨h, h'⟩ := (H.mem_iff z).1 hz
  rw [← ThomSpace.proj_toTot _ hz, ← ThomSpace.proj_toTot _ h, ← ThomSpace.proj_toTot _ h']
  exact congrArg₂ (fun a b ↦ (P a).prodMap (P' b)) (congrArg Tot.pt (H.fst_eq ⟨z, hz⟩ h))
    (congrArg Tot.pt (H.snd_eq ⟨z, hz⟩ h'))

omit [NormedSpace ℝ X] [NormedSpace ℝ X'] in
theorem mem_zeroSet_iff (z : X × X') : z ∈ zeroSet c₂ ↔ z.1 ∈ zeroSet c ∧ z.2 ∈ zeroSet c' := by
  constructor
  · intro hz
    obtain ⟨h, h'⟩ := (H.mem_iff z).1 hz.1
    have h₁ := (H.vec_eq hz.1).symm.trans hz.2
    exact ⟨⟨h, congrArg Prod.fst h₁⟩, h', congrArg Prod.snd h₁⟩
  · rintro ⟨h, h'⟩
    have hz := (H.mem_iff z).2 ⟨h.1, h'.1⟩
    exact ⟨hz, (H.vec_eq hz).trans (Prod.ext h.2 h'.2)⟩

/-- **The product of two cycles is a cycle.** -/
theorem isCycle (hc : IsCycle c) (hc' : IsCycle c') : IsCycle c₂ := by
  have h₀ : finiteSet c₂ = finiteSet c ×ˢ finiteSet c' := Set.ext H.mem_iff
  have hev {z} (hz : z ∈ finiteSet c₂) : ∀ᶠ w in 𝓝 z, w ∈ finiteSet c₂ :=
    (isOpen_finiteSet c₂).mem_nhds hz
  have hv {z} (hz : z ∈ finiteSet c₂) :
      (fun w ↦ (c₂ w).vec) =ᶠ[𝓝 z] fun w ↦ ((c w.1).vec, (c' w.2).vec) :=
    (hev hz).mono fun w hw ↦ H.vec_eq hw
  refine ⟨⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz w ↦ ?_⟩, ?_⟩
  · obtain ⟨h, h'⟩ := (H.mem_iff z).1 hz
    have h₁ := (hc.isTransverse.contDiffAt_proj _ h).comp z contDiffAt_fst
    have h₂ := (hc'.isTransverse.contDiffAt_proj _ h').comp z contDiffAt_snd
    exact ((ContinuousLinearMap.prodMapL ℝ E E E' E').contDiff.contDiffAt.comp z
      (h₁.prodMk h₂)).congr_of_eventuallyEq ((hev hz).mono fun w hw ↦ H.proj_eq hw)
  · obtain ⟨h, h'⟩ := (H.mem_iff z).1 hz
    exact (((hc.isTransverse.contDiffAt_vec _ h).comp z contDiffAt_fst).prodMk
      ((hc'.isTransverse.contDiffAt_vec _ h').comp z contDiffAt_snd)).congr_of_eventuallyEq (hv hz)
  · obtain ⟨h, h'⟩ := (H.mem_zeroSet_iff z).1 hz
    obtain ⟨a, ha⟩ := hc.isTransverse.transverse _ h w.1
    obtain ⟨b, hb⟩ := hc'.isTransverse.transverse _ h' w.2
    have h₁ : HasFDerivAt (fun x ↦ (c x).vec) _ z.1 :=
      ((hc.isTransverse.contDiffAt_vec _ h.1).differentiableAt (by norm_num)).hasFDerivAt
    have h₂ : HasFDerivAt (fun x ↦ (c' x).vec) _ z.2 :=
      ((hc'.isTransverse.contDiffAt_vec _ h'.1).differentiableAt (by norm_num)).hasFDerivAt
    have h₃ := (h₁.comp z hasFDerivAt_fst).prodMk (h₂.comp z hasFDerivAt_snd)
    refine ⟨(a, b), ?_⟩
    rw [(hv hz.1).fderiv_eq, H.proj_eq hz.1]
    refine (congrArg (fun φ ↦ (c z.1).proj.prodMap (c' z.2).proj (φ (a, b))) h₃.fderiv).trans ?_
    exact Prod.ext ha hb
  · rw [h₀]
    exact hc.isBounded.prod hc'.isBounded

omit [NormedSpace ℝ X] [NormedSpace ℝ X'] in
/-- **The pull back of a product**: `c₂^*(Φ × Φ') = c^*Φ × c'^*Φ'`. -/
theorem thomPull_crossTot {r s n : ℕ} (h : r + s = n) (Φ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r)
    (Φ' : PairH ℝ (Tot P') {z | z.vec ≠ 0} s) : thomPull c₂ (crossTot h Φ Φ') =
      cross (Z := (zeroSet c₂)ᶜ) (isClosed_zeroSet c).isOpen_compl
        (isClosed_zeroSet c').isOpen_compl
        (mem_or_mem_of_iff H.mem_zeroSet_iff) h (thomPull c Φ) (thomPull c' Φ') := by
  refine (bijective_res (isClosed_zeroSet c₂) (isOpen_finiteSet c₂) (zeroSet_subset c₂) n).1 ?_
  rw [res_thomPull]
  let π : C(finiteSet c₂, finiteSet c) := ⟨fun z ↦ ⟨z.1.1, ((H.mem_iff z).1 z.2).1⟩, by fun_prop⟩
  let π' : C(finiteSet c₂, finiteSet c') :=
    ⟨fun z ↦ ⟨z.1.2, ((H.mem_iff z).1 z.2).2⟩, by fun_prop⟩
  let A₁ : Set (finiteSet c₂) := {z | z.1.1 ∉ zeroSet c}
  let B₁ : Set (finiteSet c₂) := {z | z.1.2 ∉ zeroSet c'}
  have hA₁ : IsOpen A₁ := (isClosed_zeroSet c).isOpen_compl.preimage
    (continuous_fst.comp continuous_subtype_val)
  have hB₁ : IsOpen B₁ := (isClosed_zeroSet c').isOpen_compl.preimage
    (continuous_snd.comp continuous_subtype_val)
  have hD : {z : finiteSet c₂ | z.1 ∉ zeroSet c₂} ⊆ A₁ ∪ B₁ := fun z hz ↦
    mem_or_mem_of_iff H.mem_zeroSet_iff z.1 hz
  have m₁ : MapsTo π A₁ {x : finiteSet c | x.1 ∉ zeroSet c} := fun _ hz ↦ hz
  have m₂ : MapsTo π' B₁ {x : finiteSet c' | x.1 ∉ zeroSet c'} := fun _ hz ↦ hz
  have e₁ : pairPull (finiteMap c₂) (mapsTo_finiteMap c₂) n (crossTot h Φ Φ') =
      InvolutionSignature.relCup hA₁ hB₁ hD h
        (pairPull ((finiteMap c).comp π) ((mapsTo_finiteMap c).comp m₁) r Φ)
        (pairPull ((finiteMap c').comp π') ((mapsTo_finiteMap c').comp m₂) s Φ') := by
    refine (pairPull_pairPull _ _ _ _ _ _).trans ?_
    exact pairPull_cross_eq ((splitTot P P').comp (finiteMap c₂)) _ _ _ h hA₁ hB₁ hD _
      ((finiteMap c).comp π) ((finiteMap c').comp π') (fun z ↦ H.fst_eq z _) (fun z ↦ H.snd_eq z _)
      _ _ Φ Φ'
  have e₂ : res (finiteSet c₂) n (cross (Z := (zeroSet c₂)ᶜ) (isClosed_zeroSet c).isOpen_compl
      (isClosed_zeroSet c').isOpen_compl (mem_or_mem_of_iff H.mem_zeroSet_iff) h (thomPull c Φ)
        (thomPull c' Φ')) = InvolutionSignature.relCup hA₁ hB₁ hD h
          (pairPull ((inclMap (finiteSet c)).comp π) ((mapsTo_res _ _).comp m₁) r (thomPull c Φ))
          (pairPull ((inclMap (finiteSet c')).comp π') ((mapsTo_res _ _).comp m₂) s
            (thomPull c' Φ')) :=
    pairPull_cross_eq (inclMap (finiteSet c₂)) _ _ _ h hA₁ hB₁ hD _
      ((inclMap (finiteSet c)).comp π) ((inclMap (finiteSet c')).comp π') (fun _ ↦ rfl)
      (fun _ ↦ rfl) _ _ _ _
  have e₃ : pairPull ((inclMap (finiteSet c)).comp π) ((mapsTo_res _ _).comp m₁) r (thomPull c Φ) =
      pairPull ((finiteMap c).comp π) ((mapsTo_finiteMap c).comp m₁) r Φ :=
    (pairPull_pairPull π m₁ (inclMap (finiteSet c)) (mapsTo_res _ _) r _).symm.trans
      ((congrArg (pairPull π m₁ r) (res_thomPull c Φ)).trans (pairPull_pairPull _ _ _ _ _ _))
  have e₄ : pairPull ((inclMap (finiteSet c')).comp π') ((mapsTo_res _ _).comp m₂) s
      (thomPull c' Φ') = pairPull ((finiteMap c').comp π') ((mapsTo_finiteMap c').comp m₂) s Φ' :=
    (pairPull_pairPull π' m₂ (inclMap (finiteSet c')) (mapsTo_res _ _) s _).symm.trans
      ((congrArg (pairPull π' m₂ s) (res_thomPull c' Φ')).trans (pairPull_pairPull _ _ _ _ _ _))
  rw [e₁, e₂, e₃, e₄]

end IsSmash

end Smash

/-! ### Integrals of products -/

section Integrals

variable {X X' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] {A : Set X} {A' : Set X'} {B : Set (X × X')} {n q m : ℕ}

/-- **The integral of a product**, for a set `B = A × A'`. -/
theorem integ_cross_of_iff (hB : ∀ z, z ∈ B ↔ z.1 ∈ A ∧ z.2 ∈ A') {u : PairH ℝ X {0}ᶜ n}
    (hu : IsGenerator u) {v : PairH ℝ X' {0}ᶜ q} (hv : IsGenerator v) (h : n + q = m)
    (hA : IsBounded A) (hA' : IsBounded A') (o : IsOpen Aᶜ) (o' : IsOpen A'ᶜ)
    (y : PairH ℝ X Aᶜ n) (y' : PairH ℝ X' A'ᶜ q) :
    integ (crossAt (V := X) (W := X') h u v) B
      (cross (Z := Bᶜ) o o' (mem_or_mem_of_iff hB) h y y') = integ u A y * integ v A' y' := by
  obtain rfl : B = A ×ˢ A' := Set.ext hB
  exact integ_cross hu hv h hA hA' o o' y y'

/-- The integral of a product is zero if the degree of the first factor is not the dimension. -/
theorem integ_cross_eq_zero [FiniteDimensional ℝ X] (hB : ∀ z, z ∈ B ↔ z.1 ∈ A ∧ z.2 ∈ A')
    (hn : n ≠ finrank ℝ X) (h : n + q = m) {w : PairH ℝ (X × X') {0}ᶜ m} (hw : IsGenerator w)
    (hA : IsBounded A) (hA' : IsBounded A') (o : IsOpen Aᶜ) (o' : IsOpen A'ᶜ)
    (y : PairH ℝ X Aᶜ n) (y' : PairH ℝ X' A'ᶜ q) :
    integ w B (cross (Z := Bᶜ) o o' (mem_or_mem_of_iff hB) h y y') = 0 := by
  obtain rfl : B = A ×ˢ A' := Set.ext hB
  obtain ⟨R, hR, hQ, -⟩ := exists_ball hA hA
  have h₀ : Subsingleton (PairH ℝ X {0}ᶜ n) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_complSingleton_of_ne (ModuleCat.of ℝ ℝ) (ModuleCat.of ℝ ℝ)
      (OpenPartialHomeomorph.refl X) (mem_univ 0) rfl hn)
  have h₁ : widen hQ n y = 0 := by
    obtain ⟨z, hz⟩ := (bijective_widen (starConvex_closedBall R hR) (Metric.mem_closedBall_self hR)
      Metric.isBounded_closedBall n).2 (widen hQ n y)
    rw [← hz, Subsingleton.elim z 0, map_zero]
  have h₂ : A ×ˢ A' ⊆ Metric.closedBall (0 : X) R ×ˢ A' := prod_mono_left hQ
  rw [← integ_widen hw h₂ (Metric.isBounded_closedBall.prod hA')]
  have h₃ := pairPull_cross o o' (mem_or_mem_of_iff hB)
    (Metric.isClosed_closedBall (x := (0 : X)) (ε := R)).isOpen_compl o'
    (Z' := (Metric.closedBall (0 : X) R ×ˢ A')ᶜ) (mem_or_mem_of_notMem_prod subset_rfl) h
    (ContinuousMap.id (X × X')) (mapsTo_id_compl h₂) (ContinuousMap.id X) (ContinuousMap.id X')
    (fun _ ↦ rfl) (mapsTo_id_compl hQ) (mapsTo_id_compl subset_rfl) y y'
  refine (congrArg _ (h₃.trans ?_)).trans (map_zero _)
  exact (congrArg (fun a ↦ cross _ _ _ h a _) h₁).trans (by rw [map_zero, LinearMap.zero_apply])

end Integrals

/-! ### The index and the functional of a product -/

/-- The index of a functional on `Hᵈ(X; ℝ)`, `d = 2 m` with `m` odd, is `0`. -/
theorem cupIndex_eq_zero_of_odd {X : Type} [TopologicalSpace X] {m d : ℕ} (hm : m + m = d)
    (ho : Odd m) (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) : cupIndex hm μ = 0 := by
  have h : cupForm hm μ = 0 := QuadraticMap.ext fun x ↦ by
    have h₂ := congrArg μ (cohomologyCup_comm hm hm x x)
    rw [(ho.mul ho).neg_one_pow, neg_one_zsmul, map_neg] at h₂
    change μ _ = 0
    linarith
  rw [cupIndex, h, quadIndex_zero]

namespace OrBundle

variable {K K' : Type} [TopologicalSpace K] [TopologicalSpace K'] {ξ : OrBundle K}
  {ξ' : OrBundle K'} {X X' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] {d n d' n' D N : ℕ}
  {c₂ : C(X × X', ThomSpace (ξ.prod ξ').P)} {c : C(X, ThomSpace ξ.P)} {c' : C(X', ThomSpace ξ'.P)}
  {u : PairH ℝ X {0}ᶜ n} {v : PairH ℝ X' {0}ᶜ n'}

/-- **The Thom isomorphism of a product**: `(x × x') ⌣ (Θ × Θ') = (x ⌣ Θ) × (x' ⌣ Θ')`, for an even
rank of the first bundle. -/
theorem thomMap_crossCup (hr : Even ξ.rk) (h : d + ξ.rk = n) (h' : d' + ξ'.rk = n')
    (hD : d + d' = D) (hN : n + n' = N) (h₂ : D + (ξ.prod ξ').rk = N) (x : AbsH ℝ K d)
    (x' : AbsH ℝ K' d') : (ξ.prod ξ').thomMap h₂ (crossCup hD x x') =
      crossTot hN (ξ.thomMap h x) (ξ'.thomMap h' x') := by
  symm
  have e₁ : ξ.thomMap h x = cupPull _ (ContinuousMap.id _) h ξ.Θ (absPull ξ.proj d x) :=
    cupPull_comp (ContinuousMap.id _) ξ.proj h ξ.Θ x
  have e₂ : ξ'.thomMap h' x' = cupPull _ (ContinuousMap.id _) h' ξ'.Θ (absPull ξ'.proj d' x') :=
    cupPull_comp (ContinuousMap.id _) ξ'.proj h' ξ'.Θ x'
  have e₃ := cross_cupPull (Z := splitCompl ξ.P ξ'.P) isOpen_vec_ne_zero isOpen_vec_ne_zero
    (fun _ hz ↦ hz) h h' hN hD (t := ξ.rk + ξ'.rk) rfl h₂ ξ.Θ ξ'.Θ (absPull ξ.proj d x)
    (absPull ξ'.proj d' x')
  rw [Even.neg_one_pow (hr.mul_right _), one_zsmul] at e₃
  rw [e₁, e₂]
  refine (congrArg (pairPull (splitTot ξ.P ξ'.P) mapsTo_splitTot N) e₃).trans ?_
  refine (pairPull_cupPull _ _ _ _ _ _).trans ?_
  refine (cupPull_comp (ContinuousMap.id _) (splitTot ξ.P ξ'.P) h₂ _ _).trans ?_
  refine Eq.trans ?_ (cupPull_comp (ContinuousMap.id _) (ξ.prod ξ').proj h₂ (ξ.prod ξ').Θ _).symm
  refine congrArg (cupPull _ (ContinuousMap.id _) h₂ (ξ.prod ξ').Θ) ?_
  have hcup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
      (a : AbsH ℝ Y d) (b : AbsH ℝ Y d') : absPull f D (cohomologyCup hD a b) =
        cohomologyCup hD (absPull f d a) (absPull f d' b) :=
    cohomologyMap_cup (TopCat.ofHom f) hD a b
  rw [crossCup_apply, crossCup_apply, hcup, hcup]
  simp only [absPull_absPull]
  rfl

/-- **The functional of a product of cycles**. -/
theorem lam_crossCup (H : IsSmash (P := ξ.P) (P' := ξ'.P) c₂ c c') (hc : IsCycle c)
    (hc' : IsCycle c') (hu : IsGenerator u) (hv : IsGenerator v) (hr : Even ξ.rk)
    (h : d + ξ.rk = n) (h' : d' + ξ'.rk = n') (hD : d + d' = D) (hN : n + n' = N)
    (h₂ : D + (ξ.prod ξ').rk = N) (x : AbsH ℝ K d) (x' : AbsH ℝ K' d') :
    (ξ.prod ξ').lam h₂ (crossAt (V := X) (W := X') hN u v) c₂ (crossCup hD x x') =
      ξ.lam h u c x * ξ'.lam h' v c' x' := by
  rw [lam_apply, thomMap_crossCup hr h h' hD hN]
  refine (congrArg _ (H.thomPull_crossTot hN _ _)).trans ?_
  exact integ_cross_of_iff H.mem_zeroSet_iff hu hv hN (hc.isBounded.subset (zeroSet_subset c))
    (hc'.isBounded.subset (zeroSet_subset c')) _ _ _ _

/-- The functional of a product of cycles is zero on the products of the other bidegrees. -/
theorem lam_crossCup_eq_zero [FiniteDimensional ℝ X]
    (H : IsSmash (P := ξ.P) (P' := ξ'.P) c₂ c c') (hc : IsCycle c)
    (hc' : IsCycle c') {w : PairH ℝ (X × X') {0}ᶜ N} (hw : IsGenerator w) (hr : Even ξ.rk)
    (hX : d + ξ.rk ≠ finrank ℝ X) (hD : d + d' = D) (h₂ : D + (ξ.prod ξ').rk = N)
    (x : AbsH ℝ K d) (x' : AbsH ℝ K' d') : (ξ.prod ξ').lam h₂ w c₂ (crossCup hD x x') = 0 := by
  have hN : (d + ξ.rk) + (d' + ξ'.rk) = N := by
    change D + (ξ.rk + ξ'.rk) = N at h₂
    omega
  rw [lam_apply, thomMap_crossCup hr rfl rfl hD hN]
  refine (congrArg _ (H.thomPull_crossTot hN _ _)).trans ?_
  exact integ_cross_eq_zero H.mem_zeroSet_iff hX hN hw (hc.isBounded.subset (zeroSet_subset c))
    (hc'.isBounded.subset (zeroSet_subset c')) _ _ _ _

/-- The homeomorphism of the zero set of a product with the product of the zero sets. -/
def zeroHomeo (H : IsSmash (P := ξ.P) (P' := ξ'.P) c₂ c c') :
    (zeroSet c × zeroSet c' : Type) ≃ₜ zeroSet c₂ where
  toFun z := ⟨(z.1, z.2), (H.mem_zeroSet_iff _).2 ⟨z.1.2, z.2.2⟩⟩
  invFun := splitSet H.mem_zeroSet_iff
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (splitSet H.mem_zeroSet_iff).continuous

/-- The functional of the top cohomology of the zero set of a product. -/
theorem IsEval.apply_crossCup (H : IsSmash (P := ξ.P) (P' := ξ'.P) c₂ c c') (hc : IsCycle c)
    (hc' : IsCycle c') (hu : IsGenerator u) (hv : IsGenerator v) (hr : Even ξ.rk)
    (h : d + ξ.rk = n) (h' : d' + ξ'.rk = n') (hD : d + d' = D) (hN : n + n' = N)
    (h₂ : D + (ξ.prod ξ').rk = N) {ν : AbsH ℝ (zeroSet c₂) D →ₗ[ℝ] ℝ}
    (hν : (ξ.prod ξ').IsEval h₂ (crossAt (V := X) (W := X') hN u v) c₂ ν) :
    (∀ {μ μ'}, ξ.IsEval h u c μ → ξ'.IsEval h' v c' μ' → ∀ a b,
      ν (absPull (splitSet H.mem_zeroSet_iff) D (crossCup hD a b)) = μ a * μ' b) ∧
    ∀ i j (hi : i + j = D), i ≠ d → ∀ (a : AbsH ℝ (zeroSet c) i) (b : AbsH ℝ (zeroSet c') j),
      ν (absPull (splitSet H.mem_zeroSet_iff) D (crossCup hi a b)) = 0 := by
  have hb := hc.isBounded.subset (zeroSet_subset c)
  have hb' := hc'.isBounded.subset (zeroSet_subset c')
  have key {i j i' j'} (hi : i + ξ.rk = i') (hj : j + ξ'.rk = j') (hij : i + j = D)
      (hij' : i' + j' = N) (a : AbsH ℝ (zeroSet c) i) (b : AbsH ℝ (zeroSet c') j) {y y'}
      (hy : IsGysin hi (thomPull c ξ.Θ) a y) (hy' : IsGysin hj (thomPull c' ξ'.Θ) b y') :
      ν (absPull (splitSet H.mem_zeroSet_iff) D (crossCup hij a b)) =
        integ (crossAt (V := X) (W := X') hN u v) (zeroSet c₂)
          (cross (Z := (zeroSet c₂)ᶜ) (isClosed_zeroSet c).isOpen_compl
            (isClosed_zeroSet c').isOpen_compl (mem_or_mem_of_iff H.mem_zeroSet_iff) hij'
            y y') := by
    refine hν _ _ ?_
    have h₃ := isGysin_cross hy hy' hr (isClosed_zeroSet c).isOpen_compl
      (isClosed_zeroSet c').isOpen_compl
      H.mem_zeroSet_iff hij (j := ξ.rk + ξ'.rk) rfl hij' h₂
    rwa [← H.thomPull_crossTot] at h₃
  obtain ⟨N₁, hN₁, hAN, ρ, hρ⟩ := exists_gysin hu hc h
  obtain ⟨N₁', hN₁', hAN', ρ', hρ'⟩ := exists_gysin hv hc' h'
  have hg {i i'} (hi : i + ξ.rk = i') (a) := isGysin_gysin (isClosed_zeroSet c) hN₁ hAN ρ hρ hi
    (thomPull c ξ.Θ) a
  have hg' {i i'} (hi : i + ξ'.rk = i') (a) := isGysin_gysin (isClosed_zeroSet c') hN₁' hAN' ρ' hρ'
    hi (thomPull c' ξ'.Θ) a
  refine ⟨fun hμ hμ' a b ↦ ?_, fun i j hi hid a b ↦ ?_⟩
  · rw [key h h' hD hN a b (hg h a) (hg' h' b), hμ a _ (hg h a), hμ' b _ (hg' h' b)]
    exact integ_cross_of_iff H.mem_zeroSet_iff hu hv hN hb hb' _ _ _ _
  · have := hu.finiteDimensional
    have hi' : (i + ξ.rk) + (j + ξ'.rk) = N := by
      change D + (ξ.rk + ξ'.rk) = N at h₂
      omega
    rw [key rfl rfl hi hi' a b (hg rfl a) (hg' rfl b)]
    refine integ_cross_eq_zero H.mem_zeroSet_iff ?_ hi' (hu.crossAt hv hN) hb hb' _ _ _ _
    rw [hu.finrank_eq, ← h]
    omega

/-- **The index of a product of cycles** is the product of the indices. -/
theorem idx_eq_mul (H : IsSmash (P := ξ.P) (P' := ξ'.P) c₂ c c') (hc : IsCycle c)
    (hc' : IsCycle c') (hu : IsGenerator u) (hv : IsGenerator v) (hr : Even ξ.rk)
    (h : d + ξ.rk = n) (h' : d' + ξ'.rk = n') (hD : d + d' = D) (hN : n + n' = N)
    (h₂ : D + (ξ.prod ξ').rk = N) :
    (ξ.prod ξ').idx h₂ (crossAt (V := X) (W := X') hN u v) c₂ = ξ.idx h u c * ξ'.idx h' v c' := by
  by_cases hD4 : 4 ∣ D
  swap
  · rw [idx_eq_zero h₂ hD4]
    by_cases hd : 4 ∣ d
    · rw [idx_eq_zero h' (fun hd' ↦ hD4 (hD ▸ dvd_add hd hd')), mul_zero]
    · rw [idx_eq_zero h hd, zero_mul]
  obtain ⟨k, hk⟩ := hD4
  have hm : 2 * k + 2 * k = D := by omega
  have hc₂ := H.isCycle hc hc'
  have hw := hu.crossAt hv hN
  obtain ⟨ν, hν⟩ := exists_isEval hw hc₂ h₂
  obtain ⟨μ, hμ⟩ := exists_isEval hu hc h
  obtain ⟨μ', hμ'⟩ := exists_isEval hv hc' h'
  obtain ⟨h₃, h₄⟩ := hν.apply_crossCup H hc hc' hu hv hr h h' hD hN h₂
  have := hc.finiteDimensional hu h
  have := hc'.finiteDimensional hv h'
  let s : C(zeroSet c₂, zeroSet c × zeroSet c') := splitSet H.mem_zeroSet_iff
  rw [idx_eq hw hc₂ h₂ hm (even_two_mul k) hν, ← cupIndex_comp_absPull hm s
    (bijective_absPull_homeomorph (zeroHomeo H).symm _) ν]
  rcases Nat.even_or_odd d with ⟨m, hm₁⟩ | hd
  · have hm₂ : (2 * k - m) + (2 * k - m) = d' := by omega
    rw [cupIndex_prod hm₁.symm hm₂ hD hm (ν ∘ₗ absPull s D) μ μ' (h₃ hμ hμ') h₄]
    rcases Nat.even_or_odd m with he | ho
    · rw [idx_eq hu hc h hm₁.symm he hμ, idx_eq hv hc' h' hm₂
        ((Nat.even_sub (by omega)).2 (by simp [he])) hμ']
    · rw [cupIndex_eq_zero_of_odd _ ho, idx_eq_zero h, zero_mul, zero_mul]
      rintro ⟨l, rfl⟩
      obtain ⟨t, rfl⟩ := ho
      omega
  · rw [cupIndex_prod_of_odd hd hm (ν ∘ₗ absPull s D) h₄, idx_eq_zero h, zero_mul]
    rintro ⟨l, rfl⟩
    obtain ⟨t, ht⟩ := hd
    omega

end OrBundle

end TopComb.IndexClasses
