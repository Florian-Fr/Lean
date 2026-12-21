module

public import TopComb.BurnsideRing.Primes
public import TopComb.BurnsideRing.Induction
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Localizations of Burnside rings and induction from subgroups

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (9.8), (10.8), pp. 283, 288, for a
finite group `G`.

* `ind_mul_res`: Frobenius reciprocity `e^G_H(y · r^G_H x) = e^G_H(y) · x`, so that the images
  of induction maps form an ideal.
* `primeIdeal_eq_of_ker_mark_le`: a prime ideal `q(K, p)` containing `ker φ_L` is `q(L, p)`.
* `exists_ker_mark_le_of_ker_res_le`: a prime ideal of `A(G)` containing the kernel of the
  restriction to `H` contains `ker φ_L` for some `L ≤ H` (going up along the integral extension
  `A(G)/ker → A(H)`).
* `MarkModule L`: `ℤ` as an `A(G)`-module through `φ_L` (the book's `ℤ(L)`), and
  `nontrivial_localizedModule_markModule_iff` (10.8)(i).
* `ResBurnside H`: `A(H)` as an `A(G)`-algebra through restriction, and
  `nontrivial_localizedModule_resBurnside_iff` (10.8)(ii).
* `exists_intCast_eq_add_sum_ind` (9.8): `Ke(N) + Im(M(p))` contains an integer prime to `p`.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace TopComb

namespace BurnsideRing

variable {G : Type*} [Group G] [Finite G]

/-! ### Frobenius reciprocity -/

omit [Finite G] in
/-- For `c = gH` fixed by `K`, the subgroup `g⁻¹Kg ∩ H` of `H` is `g⁻¹Kg` in `G`. -/
lemma map_conjInter {H K : Subgroup G} {c : G ⧸ H} (hc : c ∈ fixedPointsSet K (G ⧸ H)) :
    (conjInter H K c).map H.subtype = MulAut.conj (c.out)⁻¹ • K := by
  ext g
  simp only [Subgroup.mem_map, Subgroup.coe_subtype]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [mem_conj_smul_iff, inv_inv]
    exact (mem_conjInter H).mp hh
  · intro hg
    rw [mem_conj_smul_iff, inv_inv] at hg
    have hgH : g ∈ H := by
      have := out_inv_mul_mem H hc hg
      simpa [mul_assoc] using this
    exact ⟨⟨g, hgH⟩, (mem_conjInter H).mpr hg, rfl⟩

/-- **Frobenius reciprocity**: `e^G_H(y · r^G_H x) = e^G_H(y) · x`. -/
theorem ind_mul_res (H : Subgroup G) (y : BurnsideRing H) (x : BurnsideRing G) :
    ind H (y * res H.subtype x) = ind H y * x := by
  refine ext_mark fun K => ?_
  have := Fintype.ofFinite (fixedPointsSet K (G ⧸ H))
  rw [mark_ind, map_mul (mark K), mark_ind]
  simp only [indMark, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, mark_res, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_conjInter c.2]
  congr 1
  exact (DFunLike.congr_fun
    (mark_eq_of_isConjugate (Subgroup.isConjugate_iff.mpr ⟨(c.1.out)⁻¹, rfl⟩)) x).symm

/-! ### Prime ideals containing kernels -/

lemma sub_intCast_mark_mem_ker (L : Subgroup G) (x : BurnsideRing G) :
    x - ((mark L x : ℤ) : BurnsideRing G) ∈ RingHom.ker (mark L) := by
  rw [RingHom.mem_ker, map_sub, map_intCast]
  simp

/-- If `q(K, p)` contains `ker φ_L`, then `q(L, p) = q(K, p)`. -/
theorem primeIdeal_eq_of_ker_mark_le {p : ℕ} {K L : Subgroup G}
    (h : RingHom.ker (mark L) ≤ primeIdeal K p) : primeIdeal L p = primeIdeal K p := by
  ext x
  have hx := h (sub_intCast_mark_mem_ker L x)
  have hm : ∀ n : ℤ, ((n : BurnsideRing G) ∈ primeIdeal K p ↔ (p : ℤ) ∣ n) := fun n => by
    rw [mem_primeIdeal, map_intCast, Int.cast_id]
  constructor
  · intro hL
    have := (primeIdeal K p).add_mem hx ((hm _).mpr (mem_primeIdeal.mp hL))
    simpa using this
  · intro hK
    have := (primeIdeal K p).sub_mem hK hx
    rw [sub_sub_cancel, hm] at this
    exact mem_primeIdeal.mpr this

/-- `A(H)` is integral over `A(G)` along restriction: it is a finitely generated abelian group. -/
lemma isIntegral_res (H : Subgroup G) :
    letI := (res (G₁ := H) H.subtype).toAlgebra
    Algebra.IsIntegral (BurnsideRing G) (BurnsideRing H) := by
  let _ : Algebra (BurnsideRing G) (BurnsideRing H) := (res (G₁ := H) H.subtype).toAlgebra
  have := Fintype.ofFinite (OrbitType H)
  have : Module.Finite ℤ (BurnsideRing H) :=
    Module.Finite.of_basis (basis : Module.Basis (OrbitType H) ℤ (BurnsideRing H))
  exact Algebra.IsIntegral.tower_top ℤ

/-- A prime ideal of `A(G)` containing the kernel of the restriction to `H` contains `ker φ_L`
for some `L ≤ H` (going up, Atiyah–Macdonald 5.10). -/
theorem exists_ker_mark_le_of_ker_res_le (H : Subgroup G) (q : Ideal (BurnsideRing G))
    [q.IsPrime] (h : RingHom.ker (res H.subtype) ≤ q) :
    ∃ L : Subgroup G, L ≤ H ∧ RingHom.ker (mark L) ≤ q := by
  let _ : Algebra (BurnsideRing G) (BurnsideRing H) := (res (G₁ := H) H.subtype).toAlgebra
  have := isIntegral_res H
  obtain ⟨Q, -, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q
    (⊥ : Ideal (BurnsideRing H))
    (by
      intro x hx
      rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      exact h (RingHom.mem_ker.mpr hx))
  obtain ⟨L', -, hL'⟩ := exists_sub_mark_mem Q
  refine ⟨L'.map H.subtype, Subgroup.map_subtype_le L', fun x hx => ?_⟩
  rw [← hQq, Ideal.under, Ideal.mem_comap]
  have := hL' (algebraMap (BurnsideRing G) (BurnsideRing H) x)
  change res H.subtype x - ((mark L' (res H.subtype x) : ℤ) : BurnsideRing H) ∈ Q at this
  change res H.subtype x ∈ Q
  rw [mark_res, RingHom.mem_ker.mp hx, Int.cast_zero, sub_zero] at this
  exact this

/-! ### (10.8) -/

/-- `ℤ(L)`: the integers as an `A(G)`-module through the mark `φ_L` (tom Dieck, p. 288). -/
def MarkModule (_L : Subgroup G) : Type := ℤ

instance (L : Subgroup G) : AddCommGroup (MarkModule L) := inferInstanceAs (AddCommGroup ℤ)

noncomputable instance (L : Subgroup G) : Module (BurnsideRing G) (MarkModule L) :=
  Module.compHom ℤ (mark L)

instance primeIdeal_isPrime_of_fact (H : Subgroup G) (p : ℕ) [Fact p.Prime] :
    (primeIdeal H p).IsPrime :=
  primeIdeal_isPrime H (Or.inl Fact.out)

/-- **tom Dieck IV (10.8)(i)** for finite `G`: `ℤ(L)_{q(K, p)} ≠ 0` if and only if
`q(L, p) = q(K, p)`. -/
theorem nontrivial_localizedModule_markModule_iff {p : ℕ} [Fact p.Prime] (K L : Subgroup G) :
    Nontrivial (LocalizedModule (primeIdeal K p).primeCompl (MarkModule L)) ↔
      primeIdeal L p = primeIdeal K p := by
  rw [← not_subsingleton_iff_nontrivial, LocalizedModule.subsingleton_iff]
  constructor
  · intro h
    refine primeIdeal_eq_of_ker_mark_le fun r hr => ?_
    by_contra hrq
    refine h fun m => ⟨r, hrq, ?_⟩
    change (mark L r * (show ℤ from m) : ℤ) = 0
    rw [RingHom.mem_ker.mp hr, zero_mul]
  · intro h hsub
    obtain ⟨r, hr, h1⟩ := hsub (1 : ℤ)
    change (mark L r * 1 : ℤ) = 0 at h1
    rw [mul_one] at h1
    refine hr (show r ∈ primeIdeal K p from ?_)
    rw [← h, mem_primeIdeal, h1]
    exact dvd_zero _

/-- `A(H)` as an `A(G)`-algebra through the restriction `r^G_H` (tom Dieck, p. 288). -/
def ResBurnside (H : Subgroup G) : Type _ := BurnsideRing H

noncomputable instance (H : Subgroup G) : CommRing (ResBurnside H) :=
  inferInstanceAs (CommRing (BurnsideRing H))

noncomputable instance (H : Subgroup G) : Algebra (BurnsideRing G) (ResBurnside H) :=
  (res (G₁ := H) H.subtype).toAlgebra

/-- `ker r^G_H ⊆ q(K, p)` if and only if `q(L, p) = q(K, p)` for some `L ≤ H`. -/
theorem ker_res_le_primeIdeal_iff {p : ℕ} [Fact p.Prime] (H K : Subgroup G) :
    RingHom.ker (res H.subtype) ≤ primeIdeal K p ↔
      ∃ L : Subgroup G, L ≤ H ∧ primeIdeal L p = primeIdeal K p := by
  constructor
  · intro h
    obtain ⟨L, hLH, hL⟩ := exists_ker_mark_le_of_ker_res_le H _ h
    exact ⟨L, hLH, primeIdeal_eq_of_ker_mark_le hL⟩
  · rintro ⟨L, hLH, hL⟩ r hr
    rw [← hL, mem_primeIdeal]
    have : mark (((L.subgroupOf H)).map H.subtype) r = 0 := by
      rw [← mark_res, RingHom.mem_ker.mp hr, map_zero]
    rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hLH] at this
    rw [this]
    exact dvd_zero _

/-- **tom Dieck IV (10.8)(ii)** for finite `G`: `A(H)_{q(K, p)} ≠ 0` if and only if there is
`L ≤ H` with `q(L, p) = q(K, p)`. -/
theorem nontrivial_localizedModule_resBurnside_iff {p : ℕ} [Fact p.Prime] (H K : Subgroup G) :
    Nontrivial (LocalizedModule (primeIdeal K p).primeCompl (ResBurnside H)) ↔
      ∃ L : Subgroup G, L ≤ H ∧ primeIdeal L p = primeIdeal K p := by
  rw [← ker_res_le_primeIdeal_iff, ← not_subsingleton_iff_nontrivial,
    LocalizedModule.subsingleton_iff]
  constructor
  · intro h r hr
    by_contra hrq
    refine h fun m => ⟨r, hrq, ?_⟩
    rw [Algebra.smul_def]
    change (res H.subtype r * (show BurnsideRing H from m) : BurnsideRing H) = 0
    rw [RingHom.mem_ker.mp hr, zero_mul]
  · intro h hsub
    obtain ⟨r, hr, h1⟩ := hsub (1 : ResBurnside H)
    rw [Algebra.smul_def, mul_one] at h1
    exact hr (h h1)

/-! ### (9.8) -/

/-- The `G`-map `G ×_K (K/D) → G/D`, `[g, kD] ↦ gkD`. -/
noncomputable def indQuotientFun {D K : Subgroup G} (y : IndGSet K (K ⧸ D.subgroupOf K)) : G ⧸ D :=
  Quotient.lift (fun pr : G × (K ⧸ D.subgroupOf K) => ((pr.1 * (pr.2.out : G) : G) : G ⧸ D))
    (by
      rintro ⟨g, x⟩ ⟨g', x'⟩ ⟨h, h1, h2⟩
      simp only at h1 h2
      subst h1 h2
      have key : ((h * x.out)⁻¹ * (h • x).out : K) ∈ D.subgroupOf K := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        conv_rhs => rw [← QuotientGroup.out_eq' x]
        rfl
      rw [Subgroup.mem_subgroupOf] at key
      refine QuotientGroup.eq.mpr ?_
      convert key using 1
      push_cast
      group) y

/-- **`G ×_K (K/D) ≅ G/D`** for `D ≤ K`: `e^G_K[K/D] = [G/D]`. -/
theorem ind_classOf_quotient {D K : Subgroup G} (hDK : D ≤ K) :
    ind K (classOf (K ⧸ D.subgroupOf K)) = classOf (G ⧸ D) := by
  rw [ind_classOf]
  refine classOf_congr
    { toFun := indQuotientFun
      invFun := Quotient.lift (fun g : G =>
        IndGSet.mk g ((1 : K) : K ⧸ D.subgroupOf K)) ?_
      left_inv := ?_
      right_inv := ?_
      map_smul' := ?_ }
  · intro a b hab
    have hab' : a⁻¹ * b ∈ D := QuotientGroup.leftRel_apply.mp hab
    have hK : b⁻¹ * a ∈ K := hDK (by simpa using D.inv_mem hab')
    refine Quotient.sound ⟨⟨b⁻¹ * a, hK⟩, by simp, ?_⟩
    change ((1 : K) : K ⧸ D.subgroupOf K) = ((⟨b⁻¹ * a, hK⟩ * 1 : K) : K ⧸ D.subgroupOf K)
    refine QuotientGroup.eq.mpr ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using D.inv_mem hab'
  · intro y
    induction y using Quotient.inductionOn with | h pr => ?_
    obtain ⟨g, x⟩ := pr
    refine Quotient.sound ⟨x.out, by simp [mul_assoc], ?_⟩
    change x = ((x.out * 1 : K) : K ⧸ D.subgroupOf K)
    rw [mul_one, QuotientGroup.out_eq']
  · intro y
    induction y using Quotient.inductionOn with | h g => ?_
    change ((g * (((1 : K) : K ⧸ D.subgroupOf K).out : G) : G) : G ⧸ D) = g
    refine QuotientGroup.eq.mpr ?_
    have h1 : (((1 : K) : K ⧸ D.subgroupOf K).out : K) ∈ D.subgroupOf K := by
      have := QuotientGroup.out_eq' ((1 : K) : K ⧸ D.subgroupOf K)
      rw [QuotientGroup.eq] at this
      simpa using (D.subgroupOf K).inv_mem this
    rw [Subgroup.mem_subgroupOf] at h1
    simpa [mul_assoc] using D.inv_mem h1
  · intro a y
    induction y using Quotient.inductionOn with | h pr => ?_
    change ((a * pr.1 * (pr.2.out : G) : G) : G ⧸ D) = a • ((pr.1 * (pr.2.out : G) : G) : G ⧸ D)
    rw [mul_assoc]
    rfl

/-- **tom Dieck IV (9.8)** for finite `G`, without localizing: let `N`, `M` be finite sets of
subgroups such that for each `L ≤ H ∈ N` every defining group `D` of `q(L, p)` (`p ∤ |WD|`) is
subconjugate to a member of `M`. Then `Ke(N) + Im(M)` contains an integer `n` prime to `p`:
`n = x + Σ_{K ∈ M} e^G_K(y_K)` with `r^G_H x = 0` for `H ∈ N`. (After localizing at `(p)`,
`n` becomes a unit, so that `Ke(N) + Im(M(p)) = A(G)_(p)`.) -/
theorem exists_intCast_eq_add_sum_ind {p : ℕ} [hp : Fact p.Prime] (N M : Finset (Subgroup G))
    (hM : ∀ H ∈ N, ∀ L ≤ H, ∀ D : Subgroup G, ¬ p ∣ Nat.card D.WeylGroup →
      primeIdeal D p = primeIdeal L p → ∃ K ∈ M, ∃ g : G, MulAut.conj g • D ≤ K) :
    ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ ∃ x : BurnsideRing G, (∀ H ∈ N, res H.subtype x = 0) ∧
      ∃ y : ∀ K : Subgroup G, BurnsideRing K, (n : BurnsideRing G) = x + ∑ K ∈ M, ind K (y K) := by
  classical
  let Ke : Ideal (BurnsideRing G) := N.inf fun H => RingHom.ker (res H.subtype)
  let Im : Ideal (BurnsideRing G) := Ideal.span (⋃ K ∈ M, Set.range (ind K))
  -- the elements of `Im` are sums of induced elements
  have hIm : ∀ z ∈ Im, ∃ y : ∀ K : Subgroup G, BurnsideRing K, z = ∑ K ∈ M, ind K (y K) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      simp only [Set.mem_iUnion, Set.mem_range] at hz
      obtain ⟨K, hK, y0, rfl⟩ := hz
      refine ⟨Pi.single K y0, ?_⟩
      rw [Finset.sum_eq_single_of_mem K hK fun K' _ hK' => by
        rw [Pi.single_eq_of_ne hK', map_zero]]
      rw [Pi.single_eq_same]
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨ya, rfl⟩ := ha
      obtain ⟨yb, rfl⟩ := hb
      exact ⟨ya + yb, by simp [Finset.sum_add_distrib]⟩
    | smul a b _ hb =>
      obtain ⟨yb, rfl⟩ := hb
      refine ⟨fun K => yb K * res K.subtype a, ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ind_mul_res]
      exact Finset.sum_congr rfl fun K _ => mul_comm _ _
  -- the main claim: `Ke ⊔ Im` meets the integers prime to `p`
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  let S : Submonoid (BurnsideRing G) :=
    (Ideal.span {(p : ℤ)}).primeCompl.map (Int.castRingHom (BurnsideRing G))
  have hS : ¬ Disjoint ((Ke ⊔ Im : Ideal (BurnsideRing G)) : Set (BurnsideRing G)) S := by
    intro hdisj
    obtain ⟨q, hq, hIq, hqS⟩ := Ideal.exists_le_prime_disjoint _ S hdisj
    have hKe : Ke ≤ q := le_sup_left.trans hIq
    obtain ⟨H, hHN, hH⟩ := (Ideal.IsPrime.inf_le' hq).mp hKe
    obtain ⟨L, hLH, hL⟩ := exists_ker_mark_le_of_ker_res_le H q hH
    -- `q ⊆ q(L, p)`
    have hqL : q ≤ primeIdeal L p := by
      intro x hx
      have h1 := q.sub_mem hx (hL (sub_intCast_mark_mem_ker L x))
      rw [sub_sub_cancel] at h1
      rw [mem_primeIdeal]
      by_contra hpx
      refine Set.disjoint_left.mp hqS h1 (Submonoid.mem_map.mpr ⟨mark L x, ?_, rfl⟩)
      simpa [Ideal.primeCompl, Ideal.mem_span_singleton] using hpx
    obtain ⟨D, -, hDW, hDL, -⟩ := exists_defining (p := p) L
    obtain ⟨K, hKM, g, hgK⟩ := hM H hHN L hLH D hDW hDL
    set D' := MulAut.conj g • D
    have hD' : Subgroup.IsConjugate D D' := Subgroup.isConjugate_iff.mpr ⟨g, rfl⟩
    have hz : ind K (classOf (K ⧸ D'.subgroupOf K)) ∈ primeIdeal L p :=
      hqL (hIq (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_biUnion hKM ⟨_, rfl⟩))))
    rw [ind_classOf_quotient hgK, ← hDL, primeIdeal_eq_of_isConjugate hD', mem_primeIdeal,
      classOf_quotient, mark_orbitClass, markBasis_mk_self] at hz
    refine hDW ?_
    have hW : Nat.card D'.WeylGroup = Nat.card D.WeylGroup := by
      rw [← OrbitType.weylCard_mk, ← OrbitType.weylCard_mk, OrbitType.mk_eq_mk_iff.mpr hD']
    exact_mod_cast hW ▸ hz
  rw [Set.not_disjoint_iff] at hS
  obtain ⟨z, hz, hzS⟩ := hS
  obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hzS
  obtain ⟨x, hx, w, hw, hxw⟩ := Submodule.mem_sup.mp hz
  obtain ⟨y, rfl⟩ := hIm w hw
  refine ⟨n, ?_, x, fun H hH => ?_, y, hxw.symm⟩
  · simpa [Ideal.primeCompl, Ideal.mem_span_singleton] using hn
  · exact RingHom.mem_ker.mp
      ((Finset.inf_le (f := fun H : Subgroup G => RingHom.ker (res H.subtype)) hH) hx)

end BurnsideRing

end TopComb
