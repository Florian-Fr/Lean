import SphericalRips.RipsModelHomDeg
import Mathlib.CategoryTheory.Simple

/-!
# The pyramid models `W_p = M_p ∪^h_A Q₃`

For a space `T` with an action of the rotations `K ≅ SO(2)` about the pole and a point `t₀ ∈ T`
fixed by `C₃` (in the manuscript `T = T_p = C_N(u_p)` and `t₀` the uniform law on a regular
triangle, Section `sec:marked`), the orbit map `K ⧸ C₃ → T` induces `A → M = SO(3) ×_K T`
(`triangleMap`), and

`W(T) = M ∪^h_A Q₃`

is the double mapping cylinder of `M ← A → Q₃` (`Wmodel`), the second map forgetting the marked
apex. This module derives the consequences of the Mayer–Vietoris sequence used in the proof of
`prop:Wpmodels`:

* `isIso_β_of`, `isZero_W_of`: general vanishing and isomorphism criteria;
* for `T` with the homology of `S^m`, `m ≥ 5` (the cases `p = 7, 9`):
  `Wmodel_HThree_equiv` (`H₃(W) ≃ ℤ/4`), `isZero_Wmodel_four` (`H₄(W) = 0`) and
  `isIso_Wmodel_high` (`H_k(M) ≅ H_k(W)` for `k ≥ 5`);
* `Wpmodels_five` (the case `p = 5`) under the hypothesis `hdeg` that the triangle map sends a
  generator of `H₃(A)` to `n` times a generator of `H₃(M)` with `n ≡ 2 mod 4`.

The groups `H₁(W)` and `H₂(W)` are not computed here.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Topology Set

namespace SphericalRips.ModelHom

/-! ### Consequences of the Mayer–Vietoris sequence -/

namespace DMC

variable {A M Q : Type} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace Q]
  (f : C(A, M)) (g : C(A, Q))

/-- If `H_k(A) = H_{k-1}(A) = 0`, then `H_k(M) ⊕ H_k(Q) → H_k(W)` is an isomorphism. -/
theorem isIso_β_of (k m : ℕ) (h : m + 1 = k) (hA : IsZero (HS (TopCat.of A) k))
    (hAm : IsZero (HS (TopCat.of A) m)) : IsIso (β f g k) := by
  have hm : Mono (β f g k) := (exact₂ f g k).mono_g (hA.eq_of_src _ _)
  have he : Epi (β f g k) := (exact₃ f g k m h).epi_f (hAm.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- If `H_k(M) = H_k(Q) = 0` and `H_{k-1}(A) → H_{k-1}(M) ⊕ H_{k-1}(Q)` is injective, then
`H_k(W) = 0`. -/
theorem isZero_W_of (k m : ℕ) (h : m + 1 = k) (hM : IsZero (HS (TopCat.of M) k))
    (hQ : IsZero (HS (TopCat.of Q) k)) (hα : Mono (α f g m)) :
    IsZero (HS (TopCat.of (DMC f g)) k) := by
  have hβ : β f g k = 0 := ((biprod_isZero_iff _ _).2 ⟨hM, hQ⟩).eq_of_src _ _
  have hδ : δ f g k m h = 0 := ((exact₁ f g k m h).mono_g_iff).1 hα
  exact (exact₃ f g k m h).isZero_X₂ hβ hδ

/-- `H_k(W) ≅ H_k(M)` when `H_k(A) = H_{k-1}(A) = H_k(Q) = 0`: the map `M → W` is an
isomorphism on `H_k`. -/
theorem isIso_ofM_of (k m : ℕ) (h : m + 1 = k) (hA : IsZero (HS (TopCat.of A) k))
    (hAm : IsZero (HS (TopCat.of A) m)) (hQ : IsZero (HS (TopCat.of Q) k)) :
    IsIso (hs (TopCat.ofHom (ofMMap f g)) k) := by
  have := isIso_β_of f g k m h hA hAm
  have : IsIso (biprod.inl : HS (TopCat.of M) k ⟶ HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k) :=
    (Biprod.isIso_inl_iff_isZero _ _).2 hQ
  have e : hs (TopCat.ofHom (ofMMap f g)) k = biprod.inl ≫ β f g k := by simp [β]
  rw [e]
  infer_instance

theorem inr_β (k : ℕ) : biprod.inr ≫ β f g k = hs (TopCat.ofHom (ofQMap f g)) k := by simp [β]
theorem inl_β (k : ℕ) : biprod.inl ≫ β f g k = hs (TopCat.ofHom (ofMMap f g)) k := by simp [β]

/-- Elements of a biproduct of modules are sums of their components. -/
theorem biprod_eq_add {X Y : ModuleCat.{0} ℤ} (v : ↑(X ⊞ Y)) :
    v = (biprod.inl : X ⟶ X ⊞ Y).hom ((biprod.fst : X ⊞ Y ⟶ X).hom v) +
      (biprod.inr : Y ⟶ X ⊞ Y).hom ((biprod.snd : X ⊞ Y ⟶ Y).hom v) := by
  have := congrArg (fun φ : X ⊞ Y ⟶ X ⊞ Y ↦ φ.hom v) (biprod.total (X := X) (Y := Y))
  rw [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at this
  exact this.symm

section BiprodEl

variable {X Y : ModuleCat.{0} ℤ}

theorem fst_inl (x : X) : (biprod.fst : X ⊞ Y ⟶ X).hom ((biprod.inl : X ⟶ X ⊞ Y).hom x) = x := by
  rw [← ConcreteCategory.comp_apply, biprod.inl_fst]; rfl
theorem fst_inr (y : Y) : (biprod.fst : X ⊞ Y ⟶ X).hom ((biprod.inr : Y ⟶ X ⊞ Y).hom y) = 0 := by
  rw [← ConcreteCategory.comp_apply, biprod.inr_fst]; rfl
theorem snd_inl (x : X) : (biprod.snd : X ⊞ Y ⟶ Y).hom ((biprod.inl : X ⟶ X ⊞ Y).hom x) = 0 := by
  rw [← ConcreteCategory.comp_apply, biprod.inl_snd]; rfl
theorem snd_inr (y : Y) : (biprod.snd : X ⊞ Y ⟶ Y).hom ((biprod.inr : Y ⟶ X ⊞ Y).hom y) = y := by
  rw [← ConcreteCategory.comp_apply, biprod.inr_snd]; rfl

end BiprodEl

/-- **`H_3(W) ≅ ℤ/|s|` when `H_3(M) = H_2(A) = 0`** and `g : A → Q` is multiplication by `s` on
`H_3 ≅ ℤ`. -/
theorem nonempty_HThree_equiv_zmod (hM3 : IsZero (HS (TopCat.of M) 3))
    (hA2 : IsZero (HS (TopCat.of A) 2)) {gA : HS (TopCat.of A) 3} {gQ : HS (TopCat.of Q) 3}
    (hgA : ∀ y, ∃ c : ℤ, c • gA = y) (hgQ : ∀ y, ∃ c : ℤ, c • gQ = y)
    (hgQ0 : ∀ c : ℤ, c • gQ = 0 → c = 0) {s : ℤ}
    (hsg : (hs (TopCat.ofHom g) 3).hom gA = s • gQ) :
    Nonempty (HS (TopCat.of (DMC f g)) 3 ≃+ ZMod s.natAbs) := by
  let ψ := (hs (TopCat.ofHom (ofQMap f g)) 3).hom
  let φ : ℤ →+ HS (TopCat.of (DMC f g)) 3 := zmultiplesHom _ (ψ gQ)
  have hφ (c : ℤ) : φ c = ψ (c • gQ) := by simp [φ, map_zsmul]
  have hfst (v : ↑(HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3)) :
      (biprod.fst : HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3 ⟶ _).hom v = 0 :=
    (ModuleCat.isZero_iff_subsingleton.1 hM3).elim _ _
  -- `β` is onto, since `H_2(A) = 0`.
  have hβ : Function.Surjective (β f g 3).hom :=
    (ModuleCat.epi_iff_surjective _).1 ((exact₃ f g 3 2 rfl).epi_f (hA2.eq_of_tgt _ _))
  have hψ (x : HS (TopCat.of Q) 3) :
      (β f g 3).hom ((biprod.inr : HS (TopCat.of Q) 3 ⟶ HS (TopCat.of M) 3 ⊞ _).hom x) = ψ x := by
    rw [← ConcreteCategory.comp_apply, inr_β]
  have hsurj : Function.Surjective φ := by
    intro w
    obtain ⟨v, rfl⟩ := hβ w
    obtain ⟨c, hc⟩ := hgQ ((biprod.snd : HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3 ⟶ _).hom v)
    refine ⟨c, ?_⟩
    rw [hφ, hc, ← hψ]
    conv_rhs => rw [biprod_eq_add v, hfst v, map_zero, zero_add]
  -- `α a` has only its `Q`-component.
  have hα (a : HS (TopCat.of A) 3) : (α f g 3).hom a =
      (biprod.inr : HS (TopCat.of Q) 3 ⟶ HS (TopCat.of M) 3 ⊞ _).hom
        (-(hs (TopCat.ofHom g) 3).hom a) := by
    rw [biprod_eq_add ((α f g 3).hom a), hfst, map_zero, zero_add]
    congr 1
    rw [← ConcreteCategory.comp_apply, α, biprod.lift_snd]
    rfl
  -- `ψ(g_* a) = 0`.
  have hψg (a : HS (TopCat.of A) 3) : ψ ((hs (TopCat.ofHom g) 3).hom a) = 0 := by
    have h0 := congrArg (fun φ ↦ φ.hom a) (α_β f g 3)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h0
    rw [hα, hψ, map_neg, neg_eq_zero] at h0
    exact h0
  have hker (c : ℤ) : φ c = 0 ↔ s ∣ c := by
    rw [hφ]
    constructor
    · intro h
      have hex := exact₂ f g 3
      rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
      obtain ⟨a, ha⟩ := hex (show (biprod.inr : HS (TopCat.of Q) 3 ⟶ HS (TopCat.of M) 3 ⊞ _).hom
        (c • gQ) ∈ LinearMap.ker (β f g 3).hom by rw [LinearMap.mem_ker, hψ]; exact h)
      change (α f g 3).hom a = _ at ha
      rw [hα] at ha
      have h2 := congrArg (biprod.snd : HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3 ⟶ _).hom ha
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, biprod.inr_snd] at h2
      change -(hs (TopCat.ofHom g) 3).hom a = c • gQ at h2
      obtain ⟨d, rfl⟩ := hgA a
      rw [map_zsmul, hsg, smul_smul] at h2
      have h3 : (c + d * s) • gQ = 0 := by rw [add_zsmul, ← h2, neg_add_cancel]
      exact ⟨-d, by linarith [hgQ0 _ h3]⟩
    · rintro ⟨e, rfl⟩
      rw [mul_comm, ← smul_smul, ← hsg, ← map_zsmul]
      exact hψg _
  have hK : φ.ker = AddSubgroup.zmultiples (s.natAbs : ℤ) := by
    ext c
    rw [AddMonoidHom.mem_ker, hker, Int.mem_zmultiples_iff, Int.natAbs_dvd]
  exact ⟨((QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hK)).trans (Int.quotientZMultiplesNatEquivZMod _)⟩

/-- The lattice quotient `ℤ² / ℤ (2n', -4ε) ≅ ℤ ⊕ ℤ/2` for odd `n' = 2j + 1` and `ε = ±1`. -/
theorem nonempty_quotient_equiv (j : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Nonempty ((ℤ × ℤ) ⧸ AddSubgroup.zmultiples ((2 * (2 * j + 1), -(4 * ε)) : ℤ × ℤ) ≃+
      ℤ × ZMod 2) := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let Ψ : ℤ × ℤ →+ ℤ × ZMod 2 :=
    AddMonoidHom.prod
      { toFun := fun p ↦ 2 * ε * p.1 + (2 * j + 1) * p.2
        map_zero' := by simp
        map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring }
      ((Int.castAddHom (ZMod 2)).comp
        { toFun := fun p ↦ p.1 + j * ε * p.2
          map_zero' := by simp
          map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring })
  have hΨ (p : ℤ × ℤ) :
      Ψ p = (2 * ε * p.1 + (2 * j + 1) * p.2, ((p.1 + j * ε * p.2 : ℤ) : ZMod 2)) :=
    rfl
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨t, z⟩
    refine ⟨((z.val : ℤ) * (2 * j + 1) + t * (-(j * ε)), -(2 * ε) * z.val + t), ?_⟩
    rw [hΨ]
    refine Prod.ext ?_ ?_
    · change 2 * ε * _ + (2 * j + 1) * _ = t
      linear_combination (-(2 : ℤ) * j * t) * hεε
    · change (((z.val : ℤ) * (2 * j + 1) + t * (-(j * ε)) + j * ε * (-(2 * ε) * z.val + t) : ℤ) :
        ZMod 2) = z
      have e : ((z.val : ℤ) * (2 * j + 1) + t * (-(j * ε)) + j * ε * (-(2 * ε) * z.val + t) : ℤ) =
          (z.val : ℤ) + 2 * (j * z.val * (1 - ε * ε)) := by ring
      rw [e, hεε]
      simp
  have hker : Ψ.ker = AddSubgroup.zmultiples ((2 * (2 * j + 1), -(4 * ε)) : ℤ × ℤ) := by
    ext ⟨x, y⟩
    rw [AddMonoidHom.mem_ker, hΨ, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      change 2 * ε * x + (2 * j + 1) * y = 0 at h1
      change (((x + j * ε * y : ℤ)) : ZMod 2) = 0 at h2
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
      refine ⟨k, Prod.ext ?_ ?_⟩
      · change k * (2 * (2 * j + 1)) = x
        push_cast at hk
        linear_combination (-(2 * j + 1) : ℤ) * hk + (j * ε : ℤ) * h1 + (-(2 * j * x) : ℤ) * hεε
      · change k * (-(4 * ε)) = y
        push_cast at hk
        linear_combination (2 * ε : ℤ) * hk + (-1 : ℤ) * h1 + (-(2 * j * y) : ℤ) * hεε
    · rintro ⟨k, hk⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk.symm
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine Prod.ext ?_ ?_
      · change 2 * ε * (k * (2 * (2 * j + 1))) + (2 * j + 1) * (k * (-(4 * ε))) = 0
        ring
      · change (((k * (2 * (2 * j + 1)) + j * ε * (k * (-(4 * ε))) : ℤ)) : ZMod 2) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨k * (2 * j + 1) - 2 * j * k * (ε * ε), by push_cast; ring⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Ψ hsurj)⟩

/-- **`H_3(W) ≅ ℤ ⊕ ℤ/2`** when `H_2(A) = 0`, `H_3(A)`, `H_3(M)`, `H_3(Q)` are `ℤ`, `f : A → M`
is multiplication by `n ≡ 2 (mod 4)` and `g : A → Q` by `±4` (the case `p = 5`). -/
theorem nonempty_HThree_equiv_int_prod (hA2 : IsZero (HS (TopCat.of A) 2))
    {gA : HS (TopCat.of A) 3} {gM : HS (TopCat.of M) 3} {gQ : HS (TopCat.of Q) 3}
    (hgA : ∀ y, ∃ c : ℤ, c • gA = y) (hgM : ∀ y, ∃ c : ℤ, c • gM = y)
    (hgQ : ∀ y, ∃ c : ℤ, c • gQ = y) (hgM0 : ∀ c : ℤ, c • gM = 0 → c = 0)
    (hgQ0 : ∀ c : ℤ, c • gQ = 0 → c = 0) {n s : ℤ}
    (hfn : (hs (TopCat.ofHom f) 3).hom gA = n • gM) (hgs : (hs (TopCat.ofHom g) 3).hom gA = s • gQ)
    (hn : n % 4 = 2) (hs4 : s = 4 ∨ s = -4) :
    Nonempty (HS (TopCat.of (DMC f g)) 3 ≃+ ℤ × ZMod 2) := by
  let ι₁ := (biprod.inl : HS (TopCat.of M) 3 ⟶ HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3).hom
  let ι₂ := (biprod.inr : HS (TopCat.of Q) 3 ⟶ HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3).hom
  let B := (β f g 3).hom
  let Φ : ℤ × ℤ →+ HS (TopCat.of (DMC f g)) 3 :=
    AddMonoidHom.coprod (zmultiplesHom _ (B (ι₁ gM))) (zmultiplesHom _ (B (ι₂ gQ)))
  have hΦ (x y : ℤ) : Φ (x, y) = B (ι₁ (x • gM) + ι₂ (y • gQ)) := by
    simp [Φ, AddMonoidHom.coprod_apply, map_zsmul, map_add]
  have hβ : Function.Surjective B :=
    (ModuleCat.epi_iff_surjective _).1 ((exact₃ f g 3 2 rfl).epi_f (hA2.eq_of_tgt _ _))
  have hsurj : Function.Surjective Φ := by
    intro w
    obtain ⟨v, rfl⟩ := hβ w
    obtain ⟨x, hx⟩ := hgM ((biprod.fst : HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3 ⟶ _).hom v)
    obtain ⟨y, hy⟩ := hgQ ((biprod.snd : HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3 ⟶ _).hom v)
    refine ⟨(x, y), ?_⟩
    rw [hΦ, hx, hy, ← biprod_eq_add v]
  have hα (a : HS (TopCat.of A) 3) : (α f g 3).hom a =
      ι₁ ((hs (TopCat.ofHom f) 3).hom a) + ι₂ (-(hs (TopCat.ofHom g) 3).hom a) := by
    rw [biprod_eq_add ((α f g 3).hom a)]
    congr 2
    · rw [← ConcreteCategory.comp_apply, α, biprod.lift_fst]
    · rw [← ConcreteCategory.comp_apply, α, biprod.lift_snd]; rfl
  have hker : Φ.ker = AddSubgroup.zmultiples ((n, -s) : ℤ × ℤ) := by
    ext ⟨x, y⟩
    rw [AddMonoidHom.mem_ker, hΦ, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro h
      have hex := exact₂ f g 3
      rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
      obtain ⟨a, ha⟩ := hex (show ι₁ (x • gM) + ι₂ (y • gQ) ∈ LinearMap.ker (β f g 3).hom from h)
      change (α f g 3).hom a = _ at ha
      rw [hα] at ha
      obtain ⟨d, rfl⟩ := hgA a
      have h1 := congrArg (biprod.fst : HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3 ⟶ _).hom ha
      have h2 := congrArg (biprod.snd : HS (TopCat.of M) 3 ⊞ HS (TopCat.of Q) 3 ⟶ _).hom ha
      rw [map_add, map_add, fst_inl, fst_inr, fst_inl, fst_inr, add_zero, add_zero] at h1
      rw [map_add, map_add, snd_inl, snd_inr, snd_inl, snd_inr, zero_add, zero_add] at h2
      rw [map_zsmul, hfn, smul_smul] at h1
      rw [map_zsmul, hgs, smul_smul] at h2
      have e1 : (d * n - x) • gM = 0 := by rw [sub_zsmul, h1]; abel
      have e2 : (y + d * s) • gQ = 0 := by rw [add_zsmul, ← h2, neg_add_cancel]
      have f1 := hgM0 _ e1
      have f2 := hgQ0 _ e2
      exact ⟨d, Prod.ext (by change d * n = x; linarith) (by change d * -s = y; linarith)⟩
    · rintro ⟨k, hk⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk.symm
      have h0 := congrArg (fun φ ↦ φ.hom (k • gA)) (α_β f g 3)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at h0
      have hfk : (hs (TopCat.ofHom f) 3).hom (k • gA) = (k * n) • gM := by
        rw [map_zsmul, hfn, smul_smul]
      have hgk : (hs (TopCat.ofHom g) 3).hom (k • gA) = (k * s) • gQ := by
        rw [map_zsmul, hgs, smul_smul]
      rw [hα, hfk, hgk] at h0
      change B (ι₁ ((k * n) • gM) + ι₂ ((k * -s) • gQ)) = 0
      rw [mul_neg, neg_zsmul]
      exact h0
  obtain ⟨j, hj⟩ : ∃ j, n = 2 * (2 * j + 1) := ⟨n / 4, by omega⟩
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ s = 4 * ε := by
    rcases hs4 with rfl | rfl
    exacts [⟨1, Or.inl rfl, rfl⟩, ⟨-1, Or.inr rfl, rfl⟩]
  obtain ⟨e⟩ := nonempty_quotient_equiv j hε
  rw [hj] at hker
  exact ⟨((QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)).trans e⟩

end DMC

/-! ### The models -/

variable {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T]

/-- The orbit map `K ⧸ C₃ → T`, `k C₃ ↦ k • t₀`, of a point `t₀` fixed by `C₃` (the circle of
regular triangle laws inside `T_p`). -/
def orbitC3 (t₀ : T) (h₀ : ∀ c ∈ C3, c • t₀ = t₀) : C(K ⧸ C3, T) where
  toFun := Quotient.lift (fun k : K ↦ k • t₀) (by
    intro a b h
    have h' : a⁻¹ * b ∈ C3 := QuotientGroup.leftRel_apply.1 h
    change a • t₀ = b • t₀
    rw [show b = a * (a⁻¹ * b) by group, mul_smul, h₀ _ h'])
  continuous_toFun := continuous_quot_lift _ (continuous_id.smul continuous_const)

theorem orbitC3_smul (t₀ : T) (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (k : K) (x : K ⧸ C3) :
    orbitC3 t₀ h₀ (k • x) = k • orbitC3 t₀ h₀ x := by
  induction x using QuotientGroup.induction_on with
  | H l => exact mul_smul k l t₀

/-- **The map `A = SO(3) ×_K (K ⧸ C₃) → M = SO(3) ×_K T` induced by the triangle orbit.** -/
def triangleMap (t₀ : T) (h₀ : ∀ c ∈ C3, c • t₀ = t₀) : C(Amark, Bun T) :=
  Bun.map (orbitC3 t₀ h₀) (orbitC3_smul t₀ h₀)

/-- **The model `W = M ∪^h_A Q₃`**, the double mapping cylinder of the triangle map `A → M` and
the map `A → Q₃` forgetting the marked apex. -/
abbrev Wmodel (T : Type) [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] (t₀ : T)
    (h₀ : ∀ c ∈ C3, c • t₀ = t₀) : Type :=
  DMC (triangleMap t₀ h₀) forgetApex

variable (t₀ : T) (h₀ : ∀ c ∈ C3, c • t₀ = t₀)

theorem genQ_zsmul_eq_zero {c : ℤ} (h : c • genQ = 0) : c = 0 := by
  have := congrArg HThreeQIso h
  rwa [map_zsmul, genQ, LinearEquiv.apply_symm_apply, map_zero, smul_eq_mul, mul_one] at this

theorem isZero_Q_of_three_lt {k : ℕ} (hk : 3 < k) : IsZero (HS (TopCat.of Q3) k) :=
  TopComb.CriticalSphere.isZero_rotationQuotientHomology_of_dim_lt 2 k
    (lt_of_eq_of_lt (show (2 + 1).choose 2 = 3 by rfl) hk)

/-- `H_3(A) → H_3(M) ⊕ H_3(Q₃)` is injective, since `A → Q₃` has degree `±4`. -/
theorem mono_α_three : Mono (DMC.α (triangleMap t₀ h₀) forgetApex 3) := by
  rw [ModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot]
  refine (LinearMap.ker_eq_bot').2 fun a ha ↦ ?_
  obtain ⟨s, hs4, hsg⟩ := forgetApex_HThree
  have h2 := congrArg (biprod.snd : HS (TopCat.of (Bun T)) 3 ⊞ HS (TopCat.of Q3) 3 ⟶ _).hom ha
  rw [← ConcreteCategory.comp_apply, DMC.α, biprod.lift_snd, map_zero] at h2
  obtain ⟨c, rfl⟩ := eq_zsmul_genA a
  change -(hs (TopCat.ofHom forgetApex) 3).hom (c • genA) = 0 at h2
  rw [neg_eq_zero, map_zsmul, hsg, smul_smul] at h2
  have := genQ_zsmul_eq_zero h2
  rw [mul_eq_zero] at this
  rcases this with rfl | h
  · exact zero_smul _ _
  · rcases hs4 with rfl | rfl <;> norm_num at h

section SphereHom

variable {m : ℕ} (hT : HasSphereHomology T m) (hm : 3 ≤ m)
include hT hm

/-- **`H_4(W) = 0`** (for `m ≠ 4`; in the manuscript `m = p - 2` is odd). -/
theorem isZero_Wmodel_four (hm4 : m ≠ 4) : IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) :=
  DMC.isZero_W_of _ _ 4 3 rfl (Bun.isZero_bun hT hm (by omega) (by omega) (by omega) (by omega))
    (isZero_Q_of_three_lt (by norm_num)) (mono_α_three t₀ h₀)

/-- **`H_k(M) ≅ H_k(W)` for `k ≥ 5`**, through the inclusion `M → W`. -/
theorem isIso_Wmodel_high {k : ℕ} (hk : 5 ≤ k) :
    IsIso (hs (TopCat.ofHom (DMC.ofMMap (triangleMap t₀ h₀) forgetApex)) k) :=
  DMC.isIso_ofM_of _ _ k (k - 1) (by omega) (isZero_A_of_four_le (by omega))
    (isZero_A_of_four_le (by omega)) (isZero_Q_of_three_lt (by omega))

/-- **`H_3(W) ≅ ℤ/4` when `T` has the homology of `S^m`, `m ≥ 5`** (the cases `p = 7, 9`). -/
theorem Wmodel_HThree_equiv (hm5 : 5 ≤ m) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ZMod 4) := by
  obtain ⟨s, hs4, hsg⟩ := forgetApex_HThree
  have hs : s.natAbs = 4 := by rcases hs4 with rfl | rfl <;> rfl
  rw [← hs]
  exact DMC.nonempty_HThree_equiv_zmod _ _
    (Bun.isZero_bun hT hm (by omega) (by omega) (by omega) (by omega)) isZero_A_two
    eq_zsmul_genA eq_zsmul_genQ (fun c hc ↦ genQ_zsmul_eq_zero hc) hsg

/-- **`H_k(W) ≅ H_k(M)` for `k ≥ 5`, so `H_k(W) = 0` for `k ≥ 5`, `k ≠ m, m + 2`.** -/
theorem isZero_Wmodel_high {k : ℕ} (hk : 5 ≤ k) (hkm : k ≠ m) (hkm2 : k ≠ m + 2) :
    IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) :=
  have := isIso_Wmodel_high t₀ h₀ hT hm hk
  (Bun.isZero_bun hT hm (by omega) (by omega) hkm hkm2).of_iso
    (asIso (hs (TopCat.ofHom (DMC.ofMMap (triangleMap t₀ h₀) forgetApex)) k)).symm

/-- **`H_m(W) ≅ H_m(T) ≅ ℤ` for `m ≥ 5`**: the inclusion of a fibre `T → M → W` is an isomorphism
on `H_m`, so `H_m(W)` is generated by the fibre class of `M`. -/
theorem isIso_Wmodel_fibre (hm5 : 5 ≤ m) (a : SO3) :
    IsIso (hs (TopCat.ofHom ((DMC.ofMMap (triangleMap t₀ h₀) forgetApex).comp
      (Bun.fibMap (T := T) a))) m) := by
  have := isIso_Wmodel_high t₀ h₀ hT hm hm5
  have := Bun.isIso_fibMap hT hm a
  rw [← hs_comp]
  infer_instance

/-- **`H_{m+2}(W) ≅ H_{m+2}(M) ≅ H_m(T) ≅ ℤ`.** -/
def WmodelTopIso : HS (TopCat.of (Wmodel T t₀ h₀)) (m + 2) ≅ HS (TopCat.of T) m :=
  have := isIso_Wmodel_high t₀ h₀ hT hm (k := m + 2) (by omega)
  (asIso (hs (TopCat.ofHom (DMC.ofMMap (triangleMap t₀ h₀) forgetApex)) (m + 2))).symm ≪≫
    Bun.bunTopIso hT hm

omit hm in
/-- `H_m(W) ≅ ℤ` for `m ≥ 5`. -/
theorem nonempty_Wmodel_fibre_iso (hm5 : 5 ≤ m) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) m ≅ Rz) :=
  have := isIso_Wmodel_fibre t₀ h₀ hT (by omega) hm5 1
  ⟨(asIso (hs (TopCat.ofHom ((DMC.ofMMap (triangleMap t₀ h₀) forgetApex).comp
    (Bun.fibMap (T := T) 1))) m)).symm ≪≫ Classical.choice hT.top⟩

omit hm in
/-- `H_{m+2}(W) ≅ ℤ`. -/
theorem nonempty_Wmodel_top_iso (hm3 : 3 ≤ m) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) (m + 2) ≅ Rz) :=
  ⟨WmodelTopIso t₀ h₀ hT hm3 ≪≫ Classical.choice hT.top⟩

end SphereHom

/-- **The case `p = 5`: `H_3(W) ≅ ℤ ⊕ ℤ/2`**, for `T` with the homology of `S³`, when the triangle
map `A → M` is multiplication by an integer `n ≡ 2 (mod 4)` on `H_3(A) ≅ ℤ` with respect to a
generator of `H_3(M) ≅ ℤ` (the manuscript shows `n = ±10` from the Thom isomorphism of the
pentagonal attachment; only `n mod 4` matters here). -/
theorem Wmodel_HThree_equiv_five {T : Type} [TopologicalSpace T] [MulAction K T]
    [ContinuousSMul K T] (t₀ : T) (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (hT3 : HasSphereHomology T 3)
    {gM : HS (TopCat.of (Bun T)) 3}
    (hgM : ∀ y, ∃ c : ℤ, c • gM = y) {n : ℤ} (hn : n % 4 = 2)
    (hdeg : (hs (TopCat.ofHom (triangleMap t₀ h₀)) 3).hom genA = n • gM) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ℤ × ZMod 2) := by
  obtain ⟨s, hs4, hsg⟩ := forgetApex_HThree
  -- `H_3(M) ≅ ℤ`, so the generator `gM` has infinite order.
  have : IsIso (hs (TopCat.ofHom (Bun.fibMap (T := T) 1)) 3) := Bun.isIso_fibMap hT3 le_rfl 1
  have eM : HS (TopCat.of (Bun T)) 3 ≃+ ℤ :=
    (asIso (hs (TopCat.ofHom (Bun.fibMap (T := T) 1)) 3)).toLinearEquiv.symm.toAddEquiv.trans
      (Classical.choice hT3.top).toLinearEquiv.toAddEquiv
  have hgM0 (c : ℤ) (hc : c • gM = 0) : c = 0 := by
    obtain ⟨d, hd⟩ := hgM (eM.symm 1)
    have h1 : d * eM gM = 1 := by
      have := congrArg eM hd
      rwa [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul] at this
    have h2 : c * eM gM = 0 := by
      have := congrArg eM hc
      rwa [map_zsmul, map_zero, smul_eq_mul] at this
    have hne : eM gM ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact zero_ne_one h1
    exact (mul_eq_zero.1 h2).resolve_right hne
  exact DMC.nonempty_HThree_equiv_int_prod _ _ isZero_A_two eq_zsmul_genA hgM eq_zsmul_genQ hgM0
    (fun c hc ↦ genQ_zsmul_eq_zero hc) hdeg hsg hn hs4

/-! ### `prop:Wpmodels` in degrees at least three -/

/-- **`prop:Wpmodels`, the heptagonal model `W_7`** (`T = T_7` with the homology of `S⁵`): in
degrees at least three, the nonzero integral homology of `W_7` is `H_3 ≅ ℤ/4`, `H_5 ≅ ℤ`,
`H_7 ≅ ℤ`. -/
theorem Wpmodels_seven (hT5 : HasSphereHomology T 5) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ZMod 4) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 5 ≅ Rz) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 6) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 7 ≅ Rz) ∧
      ∀ k, 8 ≤ k → IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) :=
  ⟨Wmodel_HThree_equiv t₀ h₀ hT5 (by norm_num) le_rfl,
    isZero_Wmodel_four t₀ h₀ hT5 (by norm_num) (by norm_num),
    nonempty_Wmodel_fibre_iso t₀ h₀ hT5 le_rfl,
    isZero_Wmodel_high t₀ h₀ hT5 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    nonempty_Wmodel_top_iso t₀ h₀ hT5 (by norm_num),
    fun _ hk ↦ isZero_Wmodel_high t₀ h₀ hT5 (by norm_num) (by omega) (by omega) (by omega)⟩

/-- **`prop:Wpmodels`, the nonagon model `W_9`** (`T = T_9` with the homology of `S⁷`): in degrees
at least three, the nonzero integral homology of `W_9` is `H_3 ≅ ℤ/4`, `H_7 ≅ ℤ`, `H_9 ≅ ℤ`. -/
theorem Wpmodels_nine (hT7 : HasSphereHomology T 7) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ZMod 4) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 5) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 6) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 7 ≅ Rz) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 8) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 9 ≅ Rz) ∧
      ∀ k, 10 ≤ k → IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) :=
  ⟨Wmodel_HThree_equiv t₀ h₀ hT7 (by norm_num) (by norm_num),
    isZero_Wmodel_four t₀ h₀ hT7 (by norm_num) (by norm_num),
    isZero_Wmodel_high t₀ h₀ hT7 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isZero_Wmodel_high t₀ h₀ hT7 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    nonempty_Wmodel_fibre_iso t₀ h₀ hT7 (by norm_num),
    isZero_Wmodel_high t₀ h₀ hT7 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    nonempty_Wmodel_top_iso t₀ h₀ hT7 (by norm_num),
    fun _ hk ↦ isZero_Wmodel_high t₀ h₀ hT7 (by norm_num) (by omega) (by omega) (by omega)⟩

/-- **`prop:Wpmodels`, the pentagonal model `W_5`** (`T = T_5` with the homology of `S³`), given
that the triangle map `A → M_5` is multiplication by `n ≡ 2 (mod 4)` on `H_3 ≅ ℤ`: in degrees at
least three, the nonzero integral homology of `W_5` is `H_3 ≅ ℤ ⊕ ℤ/2` and `H_5 ≅ ℤ`. -/
theorem Wpmodels_five (hT3 : HasSphereHomology T 3) {gM : HS (TopCat.of (Bun T)) 3}
    (hgM : ∀ y, ∃ c : ℤ, c • gM = y) {n : ℤ} (hn : n % 4 = 2)
    (hdeg : (hs (TopCat.ofHom (triangleMap t₀ h₀)) 3).hom genA = n • gM) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ℤ × ZMod 2) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 5 ≅ Rz) ∧
      ∀ k, 6 ≤ k → IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) :=
  ⟨Wmodel_HThree_equiv_five t₀ h₀ hT3 hgM hn hdeg,
    isZero_Wmodel_four t₀ h₀ hT3 le_rfl (by norm_num),
    nonempty_Wmodel_top_iso t₀ h₀ hT3 le_rfl,
    fun _ hk ↦ isZero_Wmodel_high t₀ h₀ hT3 le_rfl (by omega) (by omega) (by omega)⟩

end SphericalRips.ModelHom
