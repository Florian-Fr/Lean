module

public import TopComb.KTheory.Relative
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Tietze

@[expose] public section

/-!
# Inverses and excision for relative K-groups

On a normal space `X` with closed `A`, every difference element `L = (p, q, v)` has the inverse
`(q, p, vᴴ)`: the isomorphism `v ⊕ vᴴ` of `p ⊕ q` with `q ⊕ p` over `A` extends over `X`. Up to
the swap it is `[[0, vᴴ], [-v, 0]]`, the product of the elementary matrices `[[1, vᴴ], [0, 1]]`,
`[[1, 0], [-v, 1]]`, `[[1, vᴴ], [0, 1]]` (Whitehead's lemma), which extend by the Tietze extension
theorem as invertible maps of `p ⊕ q`; the polar decomposition `g (gᴴ g)^{-1/2}` (continuous
functional calculus) makes the extension a partial isometry. Hence every element of `K(X, A)` is
the class of one difference element, and `[L] = 0` iff `L ⊕ E` is trivial for a trivial `E`.

An isometric embedding `w` of `p|_A` into `ℂ^k` extends to an isometric embedding of `p` into
`ℂ^k ⊕ ℂ^N` over `X`: with a Tietze extension `W` of `w` and `D = p - p Wᴴ W p`, the matrix
`(W p, D)` is injective on the range of `p`, and `(W p, D) · φ(D)`, `φ(t) = (1 - t + t²)^{-1/2}`,
is the extension.

Excision (Atiyah, *K-Theory*, §2.4; Karoubi, *K-Theory*, II.2.35): for a closed cover
`X = B ∪ C` of a normal space, the restriction `K(X, C) → K(B, B ∩ C)` is bijective. It is
injective because trivial difference elements glue along `B ∩ C`. It is surjective because a
difference element on `(B, B ∩ C)` is equivalent to one of the form `(p, 1, v)`; extending `v` to
an isometric embedding `S` of `p` over `B`, the projection `S Sᴴ` equals the constant projection
`[[1, 0], [0, 0]]` over `B ∩ C` and glues with it over `C`.

* `TopComb.KTheory.Triple.isTrivial_sum_neg`: `L ⊕ (q, p, vᴴ)` is trivial;
* `TopComb.KTheory.Triple.cls_neg`, `TopComb.KTheory.KRel.exists_eq_cls`,
  `TopComb.KTheory.Triple.cls_eq_zero_iff`;
* `TopComb.KTheory.exists_partialIsometry_extension`: extension of isometric embeddings;
* `TopComb.KTheory.Triple.isTrivial_of_isTrivial_pull`: trivial elements glue;
* `TopComb.KTheory.KRel.restr_injective`, `TopComb.KTheory.KRel.restr_surjective`;
* `TopComb.KTheory.KRel.excision`: the excision isomorphism `K(X, C) ≃+ K(B, B ∩ C)`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set Filter Topology Algebra
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

section Spectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem spectrum_conjTranspose_mul_self_subset_Ioi {u u' : Matrix n n ℂ} (h : u' * u = 1) :
    spectrum ℝ (uᴴ * u) ⊆ Ioi 0 := by
  have h' : u * u' = 1 := mul_eq_one_comm.mp h
  have hu : IsUnit (uᴴ * u) := by
    refine IsUnit.of_mul_eq_one (u' * u'ᴴ) ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc u, h', Matrix.one_mul, ← conjTranspose_mul, h,
      conjTranspose_one]
  intro t ht
  have ht' := ht
  rw [(isHermitian_conjTranspose_mul_self u).spectrum_real_eq_range_eigenvalues] at ht'
  obtain ⟨i, rfl⟩ := ht'
  refine lt_of_le_of_ne (eigenvalues_conjTranspose_mul_self_nonneg u i) fun h0 => ?_
  rw [← h0] at ht
  exact (spectrum.zero_mem_iff ℝ).mp ht hu

/-- `s = h^{-1/2}` satisfies `s s h = 1` for a positive definite `h`. -/
theorem cfc_invSqrt_mul_self_mul {h : Matrix n n ℂ} (hsa : IsSelfAdjoint h)
    (hspec : spectrum ℝ h ⊆ Ioi 0) : cfc invSqrt h * cfc invSqrt h * h = 1 := by
  have hcont : ContinuousOn invSqrt (spectrum ℝ h) :=
    (Real.continuous_sqrt.continuousOn.inv₀ fun _ ht => (Real.sqrt_pos.mpr ht).ne').mono hspec
  have e : cfc invSqrt h * cfc invSqrt h * h = cfc (fun t => invSqrt t * invSqrt t * t) h := by
    rw [cfc_mul (fun t => invSqrt t * invSqrt t) (fun t => t) h (hcont.mul hcont)
      continuousOn_id, cfc_id' ℝ h, cfc_mul invSqrt invSqrt h hcont hcont]
  rw [e, ← cfc_one ℝ h]
  refine cfc_congr fun t ht => ?_
  have h0 : 0 < t := hspec ht
  simp only [invSqrt, Pi.one_apply]
  rw [← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']

end Spectrum

section Tietze

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] {A : Set X}

/-- Tietze extension of continuous matrix-valued functions from a closed subset. -/
theorem exists_matrix_extension {ι κ : Type*} (hA : IsClosed A) (v : A → Matrix κ ι ℂ)
    (hv : Continuous v) : ∃ w : X → Matrix κ ι ℂ, Continuous w ∧ ∀ a : A, w a = v a := by
  have : TietzeExtension (Matrix κ ι ℂ) := inferInstanceAs (TietzeExtension (κ → ι → ℂ))
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA ⟨v, hv⟩
  exact ⟨g, g.continuous, fun a => DFunLike.congr_fun hg a⟩

end Tietze

section Corner

variable {n : Type*} [Fintype n]

/-- `a'` is an inverse of `a` in the corner `e M e`. -/
def CornerInv (e a a' : Matrix n n ℂ) : Prop :=
  a' * a = e ∧ a * a' = e ∧ e * a = a ∧ a * e = a ∧ e * a' = a' ∧ a' * e = a'

theorem CornerInv.mul {e a a' b b' : Matrix n n ℂ} (ha : CornerInv e a a')
    (hb : CornerInv e b b') : CornerInv e (a * b) (b' * a') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc a', h1, ← Matrix.mul_assoc, k6, k1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, k2, ← Matrix.mul_assoc, h4, h2]
  · rw [← Matrix.mul_assoc, h3]
  · rw [Matrix.mul_assoc, k4]
  · rw [← Matrix.mul_assoc, k5]
  · rw [Matrix.mul_assoc, h6]

end Corner

section Polar

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The polar decomposition in a corner: if `g` is invertible in `e M e`, then `g s` with
`s = (uᴴ u)^{-1/2}`, `u = g + 1 - e`, is a partial isometry with initial and final projection
`e`. -/
theorem polar_corner {e g g' : Matrix n n ℂ} (he : e * e = e) (hesa : eᴴ = e)
    (hg : CornerInv e g g') :
    (g * cfc invSqrt ((g + (1 - e))ᴴ * (g + (1 - e))))ᴴ *
        (g * cfc invSqrt ((g + (1 - e))ᴴ * (g + (1 - e)))) = e ∧
      (g * cfc invSqrt ((g + (1 - e))ᴴ * (g + (1 - e)))) *
        (g * cfc invSqrt ((g + (1 - e))ᴴ * (g + (1 - e))))ᴴ = e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  set k := 1 - e with hk
  set u := g + k with hu
  set h := uᴴ * u with hh
  set s := cfc invSqrt h with hs
  have hkk : k * k = k := by rw [hk, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, he]; simp
  have hksa : kᴴ = k := by rw [hk, conjTranspose_sub, hesa, conjTranspose_one]
  have hgk : g * k = 0 := by rw [hk, Matrix.mul_sub, h4]; simp
  have hkg : k * g = 0 := by rw [hk, Matrix.sub_mul, h3]; simp
  have hg'k : g' * k = 0 := by rw [hk, Matrix.mul_sub, h6]; simp
  have hkg' : k * g' = 0 := by rw [hk, Matrix.sub_mul, h5]; simp
  have hu' : (g' + k) * u = 1 := by
    rw [hu, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, hg'k, hkg, hkk, hk]; abel
  have huu' : u * (g' + k) = 1 := mul_eq_one_comm.mp hu'
  have hsa : IsSelfAdjoint h := isHermitian_conjTranspose_mul_self u
  have hspec : spectrum ℝ h ⊆ Ioi 0 := spectrum_conjTranspose_mul_self_subset_Ioi hu'
  have hssh : s * s * h = 1 := cfc_invSqrt_mul_self_mul hsa hspec
  have hssa : sᴴ = s := cfc_predicate invSqrt h
  have hsh : Commute s h := (Commute.refl h).cfc_real invSqrt
  have hform : h = gᴴ * g + k := by
    have : gᴴ * k = 0 := by
      rw [← hksa, ← conjTranspose_mul, hkg, conjTranspose_zero]
    rw [hh, hu, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, this, hksa,
      hkg, hkk]
    abel
  have hkh : k * h = k := by
    have : k * gᴴ = 0 := by rw [← hksa, ← conjTranspose_mul, hgk, conjTranspose_zero]
    rw [hform, Matrix.mul_add, ← Matrix.mul_assoc, this, Matrix.zero_mul, zero_add, hkk]
  have hhk : h * k = k := by
    rw [hform, Matrix.add_mul, Matrix.mul_assoc, hgk, Matrix.mul_zero, zero_add, hkk]
  have hks : Commute s k := (show Commute h k from hhk.trans hkh.symm).cfc_real invSqrt
  have hsg : (g * s)ᴴ * (g * s) = s * (gᴴ * g) * s := by
    rw [conjTranspose_mul, hssa]; simp only [Matrix.mul_assoc]
  have hshs : s * h * s = 1 := by rw [Matrix.mul_assoc, ← hsh.eq, ← Matrix.mul_assoc, hssh]
  have hhss : h * (s * s) = 1 := by
    rw [← Matrix.mul_assoc, ← hsh.eq, Matrix.mul_assoc, ← hsh.eq, ← Matrix.mul_assoc, hssh]
  have hsks : s * k * s = k := by
    rw [hks.eq, Matrix.mul_assoc]
    calc k * (s * s) = (k * h) * (s * s) := by rw [hkh]
      _ = k := by rw [Matrix.mul_assoc, hhss, Matrix.mul_one]
  have hX : s * s = (g' + k) * (g' + k)ᴴ := by
    have : h * ((g' + k) * (g' + k)ᴴ) = 1 := by
      rw [hh, Matrix.mul_assoc, ← Matrix.mul_assoc u, huu', Matrix.one_mul, ← conjTranspose_mul,
        hu', conjTranspose_one]
    rw [← Matrix.mul_one (s * s), ← this, ← Matrix.mul_assoc, hssh, Matrix.one_mul]
  have hgX : g * (g' + k) = e := by rw [Matrix.mul_add, h2, hgk, add_zero]
  constructor
  · have : gᴴ * g = h - k := by rw [hform]; abel
    rw [hsg, this, Matrix.mul_sub, Matrix.sub_mul, hshs, hsks, hk]
    abel
  · calc (g * s) * (g * s)ᴴ = (g * (g' + k)) * (g * (g' + k))ᴴ := by
          rw [conjTranspose_mul, hssa, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc s,
            hX]
          simp only [Matrix.mul_assoc]
      _ = e := by rw [hgX, hesa, he]

theorem CornerInv.add_one_sub_mul {e g g' : Matrix n n ℂ} (he : e * e = e) (hg : CornerInv e g g') :
    (g' + (1 - e)) * (g + (1 - e)) = 1 := by
  obtain ⟨h1, -, h3, -, -, h6⟩ := hg
  have hkk : (1 - e) * (1 - e) = 1 - e := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, he]; simp
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, Matrix.mul_sub, h6, Matrix.sub_mul, h3,
    hkk]
  simp only [Matrix.mul_one, Matrix.one_mul]
  abel

theorem CornerInv.conjTranspose_mul_self {e g g' : Matrix n n ℂ} (he : e * e = e)
    (hesa : eᴴ = e) (hg : CornerInv e g g') :
    (g + (1 - e))ᴴ * (g + (1 - e)) = gᴴ * g + (1 - e) := by
  obtain ⟨-, -, h3, -, -, -⟩ := hg
  have hkg : (1 - e) * g = 0 := by rw [Matrix.sub_mul, h3]; simp
  have hksa : (1 - e)ᴴ = 1 - e := by rw [conjTranspose_sub, hesa, conjTranspose_one]
  have hgk : gᴴ * (1 - e) = 0 := by
    rw [← hksa, ← conjTranspose_mul, hkg, conjTranspose_zero]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hgk, hksa, hkg,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, he]
  simp

theorem cfc_invSqrt_one : cfc invSqrt (1 : Matrix n n ℂ) = 1 := by
  rw [← map_one (algebraMap ℝ (Matrix n n ℂ)), cfc_algebraMap]
  simp [invSqrt]

end Polar

section Whitehead

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The elementary matrix `[[p, p b q], [0, q]]`. -/
def elemUpper (p : Matrix ι ι ℂ) (q : Matrix κ κ ℂ) (b : Matrix ι κ ℂ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  fromBlocks p (p * b * q) 0 q

/-- The elementary matrix `[[p, 0], [q c p, q]]`. -/
def elemLower (p : Matrix ι ι ℂ) (q : Matrix κ κ ℂ) (c : Matrix κ ι ℂ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  fromBlocks p 0 (q * c * p) q

theorem cornerInv_elemUpper {p : Matrix ι ι ℂ} {q : Matrix κ κ ℂ} (hp : p * p = p)
    (hq : q * q = q) (b : Matrix ι κ ℂ) :
    CornerInv (fromBlocks p 0 0 q) (elemUpper p q b) (elemUpper p q (-b)) := by
  have hq' : ∀ x : Matrix ι κ ℂ, x * q * q = x * q := fun x => by rw [Matrix.mul_assoc, hq]
  unfold elemUpper
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [fromBlocks_multiply] <;>
    simp only [← Matrix.mul_assoc, hp, hq, hq', Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_neg, Matrix.neg_mul, add_neg_cancel, neg_add_cancel, neg_zero]

theorem cornerInv_elemLower {p : Matrix ι ι ℂ} {q : Matrix κ κ ℂ} (hp : p * p = p)
    (hq : q * q = q) (c : Matrix κ ι ℂ) :
    CornerInv (fromBlocks p 0 0 q) (elemLower p q c) (elemLower p q (-c)) := by
  have hp' : ∀ x : Matrix κ ι ℂ, x * p * p = x * p := fun x => by rw [Matrix.mul_assoc, hp]
  unfold elemLower
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [fromBlocks_multiply] <;>
    simp only [← Matrix.mul_assoc, hp, hq, hp', Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_neg, Matrix.neg_mul, add_neg_cancel, neg_add_cancel, neg_zero]

/-- Whitehead's lemma for a partial isometry: `[[0, vᴴ], [-v, 0]]` is a product of elementary
matrices. -/
theorem elemUpper_mul_elemLower_mul_elemUpper {p : Matrix ι ι ℂ} {q : Matrix κ κ ℂ}
    {v : Matrix κ ι ℂ} (hp : p * p = p) (hq : q * q = q) (h1 : vᴴ * v = p) (h2 : v * vᴴ = q) :
    elemUpper p q vᴴ * elemLower p q (-v) * elemUpper p q vᴴ = fromBlocks 0 vᴴ (-v) 0 := by
  have hvp : v * p = v := mul_eq_of_conjTranspose_mul_self h1 hp
  have hqv : q * v = v := mul_eq_of_mul_conjTranspose_self h2 hq
  have hpsa : pᴴ = p := by rw [← h1, conjTranspose_mul, conjTranspose_conjTranspose]
  have hqsa : qᴴ = q := by rw [← h2, conjTranspose_mul, conjTranspose_conjTranspose]
  have hpv : p * vᴴ = vᴴ := by rw [← hpsa, ← conjTranspose_mul, hvp]
  have hvq : vᴴ * q = vᴴ := by rw [← hqsa, ← conjTranspose_mul, hqv]
  unfold elemUpper elemLower
  rw [hpv, hvq, Matrix.mul_neg, hqv, Matrix.neg_mul, hvp, fromBlocks_multiply, fromBlocks_multiply]
  simp [h1, h2, hvp, hqv, hvq, hp, hq]

end Whitehead

section Inverse

variable {X : Type*} [TopologicalSpace X] {A : Set X}

namespace Triple

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- On a normal space with closed `A`, `L ⊕ (q, p, vᴴ)` is trivial: the isomorphism `v ⊕ vᴴ`
extends over `X` (Whitehead's lemma and the polar decomposition). -/
theorem isTrivial_sum_neg [NormalSpace X] (hA : IsClosed A) (L : Triple X A ι κ) :
    (L.sum L.neg).IsTrivial := by
  obtain ⟨V, hV, hVA⟩ := exists_matrix_extension hA L.v L.continuous_v
  obtain ⟨e, he_def⟩ : ∃ e : X → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ,
      ∀ x, e x = fromBlocks (L.p x) 0 0 (L.q x) := ⟨_, fun _ => rfl⟩
  have he : ∀ x, e x * e x = e x := fun x => by
    rw [he_def, fromBlocks_multiply]; simp [L.p_mul_self, L.q_mul_self]
  have hesa : ∀ x, (e x)ᴴ = e x := fun x => by
    rw [he_def, fromBlocks_conjTranspose]; simp [L.p_conjTranspose, L.q_conjTranspose]
  have hec : Continuous e := by
    rw [show e = fun x => fromBlocks (L.p x) 0 0 (L.q x) from funext he_def]
    exact Continuous.matrix_fromBlocks L.continuous_p continuous_const continuous_const
      L.continuous_q
  obtain ⟨g, hg_def⟩ : ∃ g : X → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ, ∀ x, g x =
      elemUpper (L.p x) (L.q x) (V x)ᴴ * elemLower (L.p x) (L.q x) (-V x) *
        elemUpper (L.p x) (L.q x) (V x)ᴴ := ⟨_, fun _ => rfl⟩
  have hg x : CornerInv (e x) (g x) (elemUpper (L.p x) (L.q x) (-(V x)ᴴ) *
      (elemLower (L.p x) (L.q x) (-(-V x)) * elemUpper (L.p x) (L.q x) (-(V x)ᴴ))) := by
    rw [hg_def, he_def]
    exact ((cornerInv_elemUpper (L.p_mul_self x) (L.q_mul_self x) (V x)ᴴ).mul
      (cornerInv_elemLower (L.p_mul_self x) (L.q_mul_self x) (-V x))).mul
        (cornerInv_elemUpper (L.p_mul_self x) (L.q_mul_self x) (V x)ᴴ)
  have hgc : Continuous g := by
    have hU : Continuous fun x => elemUpper (L.p x) (L.q x) (V x)ᴴ :=
      Continuous.matrix_fromBlocks L.continuous_p
        ((L.continuous_p.matrix_mul hV.matrix_conjTranspose).matrix_mul L.continuous_q)
        continuous_const L.continuous_q
    have hL : Continuous fun x => elemLower (L.p x) (L.q x) (-V x) :=
      Continuous.matrix_fromBlocks L.continuous_p continuous_const
        ((L.continuous_q.matrix_mul hV.neg).matrix_mul L.continuous_p) L.continuous_q
    rw [show g = _ from funext hg_def]
    exact (hU.matrix_mul hL).matrix_mul hU
  obtain ⟨s, hs_def⟩ : ∃ s : X → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ,
      ∀ x, s x = cfc invSqrt ((g x + (1 - e x))ᴴ * (g x + (1 - e x))) := ⟨_, fun _ => rfl⟩
  have hsc : Continuous s := by
    have hu : Continuous fun x => g x + (1 - e x) := hgc.add (continuous_const.sub hec)
    rw [show s = _ from funext hs_def]
    refine Continuous.cfc_of_mem_nhdsSet invSqrt (s := Ioi 0) ?_
      (hu.matrix_conjTranspose.matrix_mul hu)
      (fun x => isHermitian_conjTranspose_mul_self _)
      (Real.continuous_sqrt.continuousOn.inv₀ fun _ ht => (Real.sqrt_pos.mpr ht).ne')
    exact isOpen_Ioi.mem_nhdsSet.mpr (iUnion_subset fun x =>
      spectrum_conjTranspose_mul_self_subset_Ioi ((hg x).add_one_sub_mul (he x)))
  set J : Matrix (κ ⊕ ι) (ι ⊕ κ) ℂ := fromBlocks 0 (-1) 1 0 with hJ_def
  have hJ : Jᴴ * J = 1 := by
    rw [hJ_def, fromBlocks_conjTranspose, fromBlocks_multiply]; simp
  have hpol x : (g x * s x)ᴴ * (g x * s x) = e x ∧ (g x * s x) * (g x * s x)ᴴ = e x := by
    rw [hs_def]; exact polar_corner (he x) (hesa x) (hg x)
  refine ⟨fun x => J * (g x * s x), continuous_const.matrix_mul (hgc.matrix_mul hsc),
    fun x => ?_, fun x => ?_, fun a => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul,
      (hpol x).1, he_def]
    rfl
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (g x * s x), (hpol x).2, he_def,
      hJ_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp [sum, neg]
  · have hga : g a = fromBlocks 0 (L.v a)ᴴ (-L.v a) 0 := by
      rw [hg_def, hVA]
      exact elemUpper_mul_elemLower_mul_elemUpper (L.p_mul_self a) (L.q_mul_self a) (L.v_left a)
        (L.v_right a)
    have hsa : s a = 1 := by
      rw [hs_def, (hg a).conjTranspose_mul_self (he a) (hesa a), hga, fromBlocks_conjTranspose,
        fromBlocks_multiply, he_def]
      simp only [conjTranspose_zero, conjTranspose_neg, Matrix.zero_mul, Matrix.mul_zero,
        add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, L.v_left, L.v_right,
        conjTranspose_conjTranspose, neg_zero]
      rw [add_sub_cancel, cfc_invSqrt_one]
    show J * (g a * s a) = fromBlocks (L.v a) 0 0 (L.v a)ᴴ
    rw [hsa, Matrix.mul_one, hga, hJ_def, fromBlocks_multiply]
    simp

theorem cls_neg [NormalSpace X] (hA : IsClosed A) (L : Triple X A ι κ) : L.neg.cls = -L.cls :=
  eq_neg_of_add_eq_zero_right <| by
    rw [← cls_sum]; exact cls_eq_zero_of_isTrivial (L.isTrivial_sum_neg hA)

end Triple

namespace RelMonoid

theorem exists_add_eq_zero [NormalSpace X] (hA : IsClosed A) (a : RelMonoid X A) :
    ∃ b, a + b = 0 := by
  induction a using ind with | h L =>
  refine ⟨mk (RelObj.mk L.2.neg), ?_⟩
  rw [← mk_add]
  exact mk_eq_zero_of_isTrivial ((L.2.isTrivial_sum_neg hA).of_iso (RelObj.iso_add _ _).symm)

end RelMonoid

namespace KRel

/-- On a normal space with closed `A`, every element of `K(X, A)` is the class of a single
difference element. -/
theorem exists_eq_cls [NormalSpace X] (hA : IsClosed A) (x : KRel X A) :
    ∃ (n m : ℕ) (L : Triple X A (Fin n) (Fin m)), x = L.cls := by
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of (M := RelMonoid X A) x
  obtain ⟨b', hb'⟩ := RelMonoid.exists_add_eq_zero hA b
  have : GrothendieckAddGroup.of a - GrothendieckAddGroup.of b =
      (GrothendieckAddGroup.of (a + b') : KRel X A) := by
    rw [map_add, sub_eq_add_neg, neg_eq_of_add_eq_zero_right (a := GrothendieckAddGroup.of b)]
    rw [← map_add, hb', map_zero]
  rw [this]
  induction a + b' using RelMonoid.ind with | h L =>
  exact ⟨_, _, L.2, Triple.of_mk L⟩

end KRel

namespace Triple

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `[L] = 0` iff `L ⊕ E` is trivial for some trivial `E`. -/
theorem cls_eq_zero_iff [NormalSpace X] (hA : IsClosed A) (L : Triple X A ι κ) :
    L.cls = 0 ↔ ∃ E : RelObj X A, E.2.IsTrivial ∧ (L.sum E.2).IsTrivial := by
  constructor
  · intro h
    rw [cls, ← map_zero (GrothendieckAddGroup.of (M := RelMonoid X A)),
      grothendieck_of_eq_of_iff] at h
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := RelMonoid.exists_add_eq_zero hA c
    have h0 : RelMonoid.mk (RelObj.mk (L.reindex (Fintype.equivFin ι) (Fintype.equivFin κ))) =
        (0 : RelMonoid X A) := by
      have := congrArg (c' + ·) hc
      simp only [← add_assoc, add_comm c' c, hc', zero_add] at this
      exact this
    rw [← RelMonoid.mk_zero, RelMonoid.mk_eq_mk_iff] at h0
    obtain ⟨E, E', hE, hE', hiso⟩ := h0
    refine ⟨E, hE, ?_⟩
    exact ((isTrivial_zero.sum hE').of_iso hiso.symm).of_iso
      (((L.iso_reindex _ _).sum (Iso.refl _)).symm)
  · rintro ⟨E, hE, h⟩
    have := cls_sum L E.2
    rw [cls_eq_zero_of_isTrivial h, cls_eq_zero_of_isTrivial hE, add_zero] at this
    exact this.symm

end Triple

end Inverse

section Extension

/-- The function `t ↦ (1 - t + t²)^{-1/2}`. -/
def quadInvSqrt (t : ℝ) : ℝ := invSqrt (1 - t + t * t)

theorem quad_pos (t : ℝ) : 0 < 1 - t + t * t := by nlinarith [sq_nonneg (t - 1 / 2)]

theorem continuous_quadInvSqrt : Continuous quadInvSqrt :=
  ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_id)).sqrt.inv₀
    fun t => (Real.sqrt_pos.mpr (quad_pos t)).ne'

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The core identity of the extension: for a projection `P` and any `W`, with
`D = P - P Wᴴ W P`, the matrix `(W P, D) · φ(D)` is a partial isometry with initial projection
`P`. -/
theorem extension_core {P : Matrix ι ι ℂ} (W : Matrix κ ι ℂ) (hP : P * P = P) (hPsa : Pᴴ = P) :
    (fromRows (W * P) (P - P * Wᴴ * W * P) * cfc quadInvSqrt (P - P * Wᴴ * W * P))ᴴ *
      (fromRows (W * P) (P - P * Wᴴ * W * P) * cfc quadInvSqrt (P - P * Wᴴ * W * P)) = P := by
  obtain ⟨D, hD⟩ : ∃ D, D = P - P * Wᴴ * W * P := ⟨_, rfl⟩
  rw [← hD]
  obtain ⟨c, hc⟩ : ∃ c, c = cfc quadInvSqrt D := ⟨_, rfl⟩
  rw [← hc]
  have hDsa : Dᴴ = D := by
    rw [hD, conjTranspose_sub, hPsa]; simp [conjTranspose_mul, hPsa, Matrix.mul_assoc]
  have hDsa' : IsSelfAdjoint D := hDsa
  have hPD : P * D = D := by
    rw [hD, Matrix.mul_sub, hP]; simp only [← Matrix.mul_assoc, hP]
  have hDP : D * P = D := by
    rw [hD, Matrix.sub_mul, hP, Matrix.mul_assoc _ P P, hP]
  have hcsa : cᴴ = c := hc ▸ cfc_predicate quadInvSqrt D
  have hcD : Commute c D := hc ▸ (Commute.refl D).cfc_real quadInvSqrt
  have hPc : Commute P c :=
    hc ▸ ((show Commute D P from hDP.trans hPD.symm).cfc_real quadInvSqrt).symm
  have hX : P * Wᴴ * W * P = P - D := by rw [hD]; abel
  have h1 : (W * P)ᴴ * (W * P) = P - D := by
    rw [conjTranspose_mul, hPsa, ← hX]; simp only [Matrix.mul_assoc]
  have hS₀ : (fromRows (W * P) D)ᴴ * fromRows (W * P) D = P * (1 - D + D * D) := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, h1, hDsa,
      Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hPD, ← Matrix.mul_assoc, hPD]
  have hpoly : cfc (fun t : ℝ => 1 - t + t * t) D = 1 - D + D * D := by
    rw [cfc_add (a := D) (fun t : ℝ => 1 - t) (fun t => t * t),
      cfc_sub (a := D) (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => t), cfc_const_one ℝ D,
      cfc_id' ℝ D, cfc_mul (fun t : ℝ => t) (fun t => t) D, cfc_id' ℝ D]
  have hcc : c * c * (1 - D + D * D) = 1 := by
    have hφ := continuous_quadInvSqrt.continuousOn (s := spectrum ℝ D)
    rw [← hpoly, hc, ← cfc_mul quadInvSqrt quadInvSqrt D, ← cfc_mul _ _ D, ← cfc_one ℝ D]
    refine cfc_congr fun t _ => ?_
    have h0 := quad_pos t
    simp only [quadInvSqrt, invSqrt, Pi.one_apply]
    rw [← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  have hcq : Commute c (1 - D + D * D) :=
    ((Commute.one_right c).sub_right hcD).add_right (hcD.mul_right hcD)
  calc (fromRows (W * P) D * c)ᴴ * (fromRows (W * P) D * c)
        = c * ((fromRows (W * P) D)ᴴ * fromRows (W * P) D) * c := by
          rw [conjTranspose_mul, hcsa]; simp only [Matrix.mul_assoc]
    _ = c * (P * (1 - D + D * D)) * c := by rw [hS₀]
    _ = P * (c * c * (1 - D + D * D)) := by
          rw [← Matrix.mul_assoc c P, ← hPc.eq, Matrix.mul_assoc P c, Matrix.mul_assoc P,
            Matrix.mul_assoc c _ c, ← hcq.eq, ← Matrix.mul_assoc c c]
    _ = P := by rw [hcc, Matrix.mul_one]

omit [DecidableEq ι] in
theorem isSelfAdjoint_extensionD {P : Matrix ι ι ℂ} (W : Matrix κ ι ℂ) (hPsa : Pᴴ = P) :
    IsSelfAdjoint (P - P * Wᴴ * W * P) := by
  show (P - P * Wᴴ * W * P)ᴴ = _
  rw [conjTranspose_sub, hPsa]; simp [conjTranspose_mul, hPsa, Matrix.mul_assoc]

theorem cfc_quadInvSqrt_zero : cfc quadInvSqrt (0 : Matrix ι ι ℂ) = 1 := by
  rw [← map_zero (algebraMap ℝ (Matrix ι ι ℂ)), cfc_algebraMap]
  simp [quadInvSqrt, invSqrt]

/-- Extension of isometric embeddings: on a normal space, a partial isometry `w` over a closed
`A` with initial projection `p|_A` extends, after adding `ℂ^ι` to the target, to a partial
isometry over `X` with initial projection `p`. -/
theorem exists_partialIsometry_extension {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {A : Set X} (hA : IsClosed A) {p : X → Matrix ι ι ℂ} (hp : Continuous p)
    (hpp : ∀ x, p x * p x = p x) (hpsa : ∀ x, (p x)ᴴ = p x) (w : A → Matrix κ ι ℂ)
    (hw : Continuous w) (hw1 : ∀ a : A, (w a)ᴴ * w a = p a) :
    ∃ S : X → Matrix (κ ⊕ ι) ι ℂ, Continuous S ∧ (∀ x, (S x)ᴴ * S x = p x) ∧
      ∀ a : A, S a = fromRows (w a) 0 := by
  obtain ⟨W, hW, hWA⟩ := exists_matrix_extension hA w hw
  have hD : Continuous fun x => p x - p x * (W x)ᴴ * W x * p x :=
    hp.sub (((hp.matrix_mul hW.matrix_conjTranspose).matrix_mul hW).matrix_mul hp)
  refine ⟨fun x => fromRows (W x * p x) (p x - p x * (W x)ᴴ * W x * p x) *
      cfc quadInvSqrt (p x - p x * (W x)ᴴ * W x * p x), ?_,
    fun x => extension_core (W x) (hpp x) (hpsa x), fun a => ?_⟩
  · exact (continuous_fromRows (hW.matrix_mul hp) hD).matrix_mul
      (Continuous.cfc_of_mem_nhdsSet quadInvSqrt (s := univ) univ_mem hD
        (fun x => isSelfAdjoint_extensionD (W x) (hpsa x)) continuous_quadInvSqrt.continuousOn)
  · have hwp : w a * p a = w a := mul_eq_of_conjTranspose_mul_self (hw1 a) (hpp a)
    have h0 : p a - p a * (w a)ᴴ * w a * p a = 0 := by
      rw [Matrix.mul_assoc (p a), hw1, hpp, hpp, sub_self]
    show fromRows (W a * p a) (p a - p a * (W a)ᴴ * W a * p a) *
      cfc quadInvSqrt (p a - p a * (W a)ᴴ * W a * p a) = _
    rw [hWA, h0, cfc_quadInvSqrt_zero, Matrix.mul_one, hwp]

end Extension

section Glue

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Continuous functions on the two sets of a closed cover that agree on the intersection glue
to a continuous function. -/
theorem exists_glue {B C : Set X} (hB : IsClosed B) (hC : IsClosed C) (hBC : B ∪ C = univ)
    (f : B → Z) (g : C → Z) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x (h₁ : x ∈ B) (h₂ : x ∈ C), f ⟨x, h₁⟩ = g ⟨x, h₂⟩) :
    ∃ F : X → Z, Continuous F ∧ (∀ b : B, F b = f b) ∧ ∀ c : C, F c = g c := by
  have hmem : ∀ x, x ∉ B → x ∈ C := fun x hx => by
    have : x ∈ B ∪ C := hBC ▸ mem_univ x
    exact this.resolve_left hx
  classical
  let F : X → Z := fun x => if h : x ∈ B then f ⟨x, h⟩ else g ⟨x, hmem x h⟩
  have hFB : ∀ b : B, F b = f b := fun b => by simp [F, b.2]
  have hFC : ∀ c : C, F c = g c := fun c => by
    by_cases h : (c : X) ∈ B
    · simp only [F, h, ↓reduceDIte]; exact hfg c h c.2
    · simp only [F, h, ↓reduceDIte]
  refine ⟨F, ?_, hFB, hFC⟩
  rw [← continuousOn_univ, ← hBC]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hB hC
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((funext hFB : B.domRestrict F = f) ▸ hf :)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((funext hFC : C.domRestrict F = g) ▸ hg :)

end Glue

section Excision

variable {X : Type*} [TopologicalSpace X] {A : Set X}

theorem one_sub_mul_one_sub {μ : Type*} [Fintype μ] [DecidableEq μ] {r : Matrix μ μ ℂ}
    (h : r * r = r) : (1 - r) * (1 - r) = 1 - r := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h]; simp

theorem conjTranspose_one_sub {μ : Type*} [Fintype μ] [DecidableEq μ] {r : Matrix μ μ ℂ}
    (h : rᴴ = r) : (1 - r)ᴴ = 1 - r := by
  rw [conjTranspose_sub, h, conjTranspose_one]

namespace Triple

variable {μ ι κ : Type*} [Fintype μ] [Fintype ι] [Fintype κ]

/-- The difference element `(r, r, r|_A)` of a family of projections `r`. -/
def diag (r : X → Matrix μ μ ℂ) (hr : Continuous r) (hr1 : ∀ x, r x * r x = r x)
    (hr2 : ∀ x, (r x)ᴴ = r x) : Triple X A μ μ where
  p := r
  q := r
  v a := r a
  continuous_p := hr
  continuous_q := hr
  continuous_v := hr.comp continuous_subtype_val
  p_mul_self := hr1
  p_conjTranspose := hr2
  q_mul_self := hr1
  q_conjTranspose := hr2
  v_left a := by rw [hr2, hr1]
  v_right a := by rw [hr2, hr1]

theorem isTrivial_diag (r : X → Matrix μ μ ℂ) (hr : Continuous r) (hr1 : ∀ x, r x * r x = r x)
    (hr2 : ∀ x, (r x)ᴴ = r x) : (diag (A := A) r hr hr1 hr2).IsTrivial :=
  ⟨r, hr, fun x => by rw [hr2, hr1]; rfl, fun x => by rw [hr2, hr1]; rfl, fun _ => rfl⟩

/-- For a closed cover `X = B ∪ C`, a difference element on `(X, C)` is trivial if its
restriction to `(B, B ∩ C)` is: the extensions glue along `B ∩ C`. -/
theorem isTrivial_of_isTrivial_pull {B C : Set X} (hB : IsClosed B) (hC : IsClosed C)
    (hBC : B ∪ C = univ) (L : Triple X C ι κ)
    (h : (L.pull (B := (Subtype.val ⁻¹' C : Set B)) (KRel.incl B) fun _ h => h).IsTrivial) :
    L.IsTrivial := by
  obtain ⟨Y, hY, hY1, hY2, hYA⟩ := h
  obtain ⟨F, hF, hFB, hFC⟩ := exists_glue hB hC hBC Y L.v hY L.continuous_v
    fun x h₁ h₂ => hYA ⟨⟨x, h₁⟩, h₂⟩
  have hmem : ∀ x, x ∉ B → x ∈ C := fun x hx => by
    have : x ∈ B ∪ C := hBC ▸ mem_univ x
    exact this.resolve_left hx
  refine ⟨F, hF, fun x => ?_, fun x => ?_, hFC⟩
  · by_cases hx : x ∈ B
    · rw [show F x = Y ⟨x, hx⟩ from hFB ⟨x, hx⟩]; exact hY1 ⟨x, hx⟩
    · rw [show F x = L.v ⟨x, hmem x hx⟩ from hFC ⟨x, hmem x hx⟩]; exact L.v_left _
  · by_cases hx : x ∈ B
    · rw [show F x = Y ⟨x, hx⟩ from hFB ⟨x, hx⟩]; exact hY2 ⟨x, hx⟩
    · rw [show F x = L.v ⟨x, hmem x hx⟩ from hFC ⟨x, hmem x hx⟩]; exact L.v_right _

variable [DecidableEq μ] [DecidableEq ι] [DecidableEq κ]

/-- The trivial difference element `(1, 1, 1)`. -/
def one (X : Type*) [TopologicalSpace X] (A : Set X) (μ : Type*) [Fintype μ] [DecidableEq μ] :
    Triple X A μ μ :=
  diag (fun _ => 1) continuous_const (fun _ => Matrix.one_mul 1) fun _ => conjTranspose_one

/-- The difference element `(1 - p, 1 - p, 1 - p)`. -/
def complP (L : Triple X A ι κ) : Triple X A ι ι :=
  diag (fun x => 1 - L.p x) (continuous_const.sub L.continuous_p)
    (fun x => one_sub_mul_one_sub (L.p_mul_self x))
    (fun x => conjTranspose_one_sub (L.p_conjTranspose x))

/-- The difference element `(1 - q, 1 - q, 1 - q)`. -/
def complQ (L : Triple X A ι κ) : Triple X A κ κ :=
  diag (fun x => 1 - L.q x) (continuous_const.sub L.continuous_q)
    (fun x => one_sub_mul_one_sub (L.q_mul_self x))
    (fun x => conjTranspose_one_sub (L.q_conjTranspose x))

omit [DecidableEq κ] in
/-- A trivial element plus `(1 - p, 1 - p, 1 - p)` is isomorphic to `(1, 1, 1)`. -/
theorem IsTrivial.iso_sum_complP {E : Triple X A ι κ} (hE : E.IsTrivial) :
    (E.sum E.complP).Iso (one X A ι) := by
  obtain ⟨w, hw, hw1, hw2, hwA⟩ := hE
  have hwp x : w x * E.p x = w x := mul_eq_of_conjTranspose_mul_self (hw1 x) (E.p_mul_self x)
  have hwk x : w x * (1 - E.p x) = 0 := by rw [Matrix.mul_sub, hwp, Matrix.mul_one, sub_self]
  have hkw x : (1 - E.p x) * (w x)ᴴ = 0 := by
    rw [← conjTranspose_one_sub (E.p_conjTranspose x), ← conjTranspose_mul, hwk,
      conjTranspose_zero]
  have hpk x : E.p x * (1 - E.p x) = 0 := by
    rw [Matrix.mul_sub, E.p_mul_self, Matrix.mul_one, sub_self]
  have hkp x : (1 - E.p x) * E.p x = 0 := by
    rw [Matrix.sub_mul, E.p_mul_self, Matrix.one_mul, sub_self]
  have hk x := one_sub_mul_one_sub (E.p_mul_self x)
  have hksa x := conjTranspose_one_sub (E.p_conjTranspose x)
  refine ⟨fun x => fromCols (E.p x) (1 - E.p x), fun x => fromCols ((w x)ᴴ) (1 - E.p x),
    continuous_fromCols E.continuous_p (continuous_const.sub E.continuous_p),
    continuous_fromCols hw.matrix_conjTranspose (continuous_const.sub E.continuous_p),
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun a => ?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      E.p_conjTranspose, E.p_mul_self, hksa, hk, hpk, hkp]
    rfl
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      E.p_conjTranspose, E.p_mul_self, hksa, hk, add_sub_cancel]
    rfl
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      conjTranspose_conjTranspose, hw2, hksa, hk, hwk, hkw]
    rfl
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_conjTranspose, hw1, hksa, hk, add_sub_cancel]
    rfl
  · show 1 * fromCols (E.p a) (1 - E.p a) =
      fromCols ((w a)ᴴ) (1 - E.p a) * fromBlocks (E.v a) 0 0 (1 - E.p a)
    rw [fromCols_mul_fromBlocks, ← hwA, hw1, hk, Matrix.one_mul]
    simp

omit [DecidableEq κ] in
theorem isTrivial_complP (L : Triple X A ι κ) : L.complP.IsTrivial := isTrivial_diag _ _ _ _

omit [DecidableEq ι] in
theorem isTrivial_complQ (L : Triple X A ι κ) : L.complQ.IsTrivial := isTrivial_diag _ _ _ _

theorem isTrivial_one : (one X A μ).IsTrivial := isTrivial_diag _ _ _ _

omit [DecidableEq ι] in
/-- Adding `(1 - q, 1 - q, 1 - q)` and transporting, every difference element becomes isomorphic
to one whose second projection is `1`. -/
theorem exists_iso_q_eq_one (L : Triple X A ι κ) :
    ∃ N : Triple X A (ι ⊕ κ) κ, (∀ x, N.q x = 1) ∧ (L.sum L.complQ).Iso N := by
  have hk x := one_sub_mul_one_sub (L.q_mul_self x)
  have hksa x := conjTranspose_one_sub (L.q_conjTranspose x)
  have hqk x : L.q x * (1 - L.q x) = 0 := by
    rw [Matrix.mul_sub, L.q_mul_self, Matrix.mul_one, sub_self]
  have hkq x : (1 - L.q x) * L.q x = 0 := by
    rw [Matrix.sub_mul, L.q_mul_self, Matrix.one_mul, sub_self]
  have ht1 x : (fromCols (L.q x) (1 - L.q x))ᴴ * fromCols (L.q x) (1 - L.q x) =
      (L.sum L.complQ).q x := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      L.q_conjTranspose, hksa, L.q_mul_self, hk, hqk, hkq]
    rfl
  have ht2 x : fromCols (L.q x) (1 - L.q x) * (fromCols (L.q x) (1 - L.q x))ᴴ = 1 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      L.q_conjTranspose, hksa, L.q_mul_self, hk, add_sub_cancel]
  have hs x : ((L.sum L.complQ).p x)ᴴ * (L.sum L.complQ).p x = (L.sum L.complQ).p x := by
    rw [p_conjTranspose, p_mul_self]
  have hs' x : (L.sum L.complQ).p x * ((L.sum L.complQ).p x)ᴴ = (L.sum L.complQ).p x := by
    rw [p_conjTranspose, p_mul_self]
  exact ⟨(L.sum L.complQ).transport (L.sum L.complQ).p (fun _ => 1) (L.sum L.complQ).p _
    (L.sum L.complQ).continuous_p
    (continuous_fromCols L.continuous_q (continuous_const.sub L.continuous_q)) hs hs' ht1 ht2,
    fun _ => rfl, iso_transport _ _ _ _ _ _ _ _ _ _ _⟩

end Triple

namespace KRel

variable [NormalSpace X] {B C : Set X}

/-- The restriction map of the excision theorem, `K(X, C) → K(B, B ∩ C)`. -/
abbrev restr (B C : Set X) : KRel X C →+ KRel B (Subtype.val ⁻¹' C : Set B) :=
  pull (KRel.incl B) (show ∀ y ∈ (Subtype.val ⁻¹' C : Set B), KRel.incl B y ∈ C from
    fun _ h => h)

/-- Injectivity in excision: for a closed cover `X = B ∪ C`, a class on `(X, C)` vanishing on
`(B, B ∩ C)` vanishes. -/
theorem restr_injective (hB : IsClosed B) (hC : IsClosed C) (hBC : B ∪ C = univ) :
    Function.Injective (restr B C) := by
  have : NormalSpace B := hB.isClosedEmbedding_subtypeVal.normalSpace
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, m, L, rfl⟩ := exists_eq_cls hC x
  rw [restr, pull_cls, Triple.cls_eq_zero_iff
    (hC.preimage continuous_subtype_val) _] at hx
  obtain ⟨⟨⟨k, l⟩, E⟩, hE, hLE⟩ := hx
  have h1 : (L.sum (Triple.one X C (Fin k))).IsTrivial := by
    refine Triple.isTrivial_of_isTrivial_pull hB hC hBC _ ?_
    refine (hLE.sum (Triple.isTrivial_complP E)).of_iso ?_
    exact (Triple.iso_sum_assoc _ _ _).trans
      ((Triple.Iso.refl _).sum (Triple.IsTrivial.iso_sum_complP hE))
  have h2 := Triple.cls_eq_zero_of_isTrivial h1
  rwa [Triple.cls_sum, Triple.cls_eq_zero_of_isTrivial Triple.isTrivial_one, add_zero] at h2

/-- Surjectivity in excision, for difference elements whose second projection is `1`: the
isomorphism over `B ∩ C` extends to a partial isometry over `B`, whose final projection glues
with a constant projection over `C`. -/
theorem exists_restr_eq_cls {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (hB : IsClosed B) (hC : IsClosed C) (hBC : B ∪ C = univ)
    (N : Triple B (Subtype.val ⁻¹' C : Set B) ι κ) (hNq : ∀ x, N.q x = 1) :
    ∃ L : Triple X C (κ ⊕ ι) (κ ⊕ ι), restr B C L.cls = N.cls := by
  have : NormalSpace B := hB.isClosedEmbedding_subtypeVal.normalSpace
  have hA' : IsClosed (Subtype.val ⁻¹' C : Set B) := hC.preimage continuous_subtype_val
  obtain ⟨S, hS, hS1, hSA⟩ := exists_partialIsometry_extension hA' N.continuous_p N.p_mul_self
    N.p_conjTranspose N.v N.continuous_v N.v_left
  obtain ⟨t, ht⟩ : ∃ t : Matrix (κ ⊕ ι) κ ℂ, t = fromRows 1 0 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ, F = fromBlocks 1 0 0 0 := ⟨_, rfl⟩
  have htt : t * tᴴ = F := by
    rw [ht, hF, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
    simp
  have htt' : tᴴ * t = 1 := by
    rw [ht, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp
  have hFF : F * F = F := by rw [hF, fromBlocks_multiply]; simp
  have hFsa : Fᴴ = F := by rw [hF, fromBlocks_conjTranspose]; simp
  have hSp b : S b * N.p b = S b := mul_eq_of_conjTranspose_mul_self (hS1 b) (N.p_mul_self b)
  have hRA (a : (Subtype.val ⁻¹' C : Set B)) : S a * (S a)ᴴ = F := by
    rw [hSA a, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols, hF,
      N.v_right, hNq]
    simp
  obtain ⟨R, hR, hRB, hRC⟩ := exists_glue hB hC hBC (fun b => S b * (S b)ᴴ) (fun _ => F)
    (hS.matrix_mul hS.matrix_conjTranspose) continuous_const fun x h₁ h₂ => hRA ⟨⟨x, h₁⟩, h₂⟩
  have hmem : ∀ x, x ∉ B → x ∈ C := fun x hx => by
    have : x ∈ B ∪ C := hBC ▸ mem_univ x
    exact this.resolve_left hx
  have hRp x : R x * R x = R x ∧ (R x)ᴴ = R x := by
    by_cases hx : x ∈ B
    · rw [show R x = S ⟨x, hx⟩ * (S ⟨x, hx⟩)ᴴ from hRB ⟨x, hx⟩]
      refine ⟨?_, by rw [conjTranspose_mul, conjTranspose_conjTranspose]⟩
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S ⟨x, hx⟩)ᴴ, hS1, ← Matrix.mul_assoc, hSp]
    · rw [show R x = F from hRC ⟨x, hmem x hx⟩]
      exact ⟨hFF, hFsa⟩
  let L : Triple X C (κ ⊕ ι) (κ ⊕ ι) :=
    { p := R
      q := fun _ => F
      v := fun _ => F
      continuous_p := hR
      continuous_q := continuous_const
      continuous_v := continuous_const
      p_mul_self := fun x => (hRp x).1
      p_conjTranspose := fun x => (hRp x).2
      q_mul_self := fun _ => hFF
      q_conjTranspose := fun _ => hFsa
      v_left := fun c => by rw [hFsa, hFF, hRC c]
      v_right := fun _ => by rw [hFsa, hFF] }
  refine ⟨L, ?_⟩
  rw [restr, pull_cls]
  refine (Triple.cls_eq_of_iso ⟨S, fun _ => t, hS, continuous_const, hS1, fun b => (hRB b).symm,
    fun b => by rw [htt', hNq], fun _ => htt, fun a => ?_⟩).symm
  show F * S a = t * N.v a
  rw [hSA a, hF, ht, fromRows_mul, fromBlocks_mul_fromRows]
  simp

/-- Surjectivity in excision. -/
theorem restr_surjective (hB : IsClosed B) (hC : IsClosed C) (hBC : B ∪ C = univ) :
    Function.Surjective (restr B C) := by
  have : NormalSpace B := hB.isClosedEmbedding_subtypeVal.normalSpace
  intro y
  obtain ⟨n, m, M, rfl⟩ := exists_eq_cls (hC.preimage continuous_subtype_val) y
  obtain ⟨N, hNq, hMN⟩ := M.exists_iso_q_eq_one
  obtain ⟨L, hL⟩ := exists_restr_eq_cls hB hC hBC N hNq
  refine ⟨L.cls, hL.trans ?_⟩
  rw [← Triple.cls_eq_of_iso hMN, Triple.cls_sum,
    Triple.cls_eq_zero_of_isTrivial (Triple.isTrivial_complQ M), add_zero]

/-- **Excision** (cf. Atiyah, *K-theory*, §2.4 and §2.6): for a closed cover
`X = B ∪ C` of a normal space, restriction `K(X, C) → K(B, B ∩ C)` is an isomorphism. -/
noncomputable def excision (hB : IsClosed B) (hC : IsClosed C) (hBC : B ∪ C = univ) :
    KRel X C ≃+ KRel B (Subtype.val ⁻¹' C : Set B) :=
  AddEquiv.ofBijective (restr B C) ⟨restr_injective hB hC hBC, restr_surjective hB hC hBC⟩

theorem excision_apply (hB : IsClosed B) (hC : IsClosed C) (hBC : B ∪ C = univ)
    (x : KRel X C) : excision hB hC hBC x = restr B C x := rfl

theorem excision_cls {ι κ : Type*} [Fintype ι] [Fintype κ] (hB : IsClosed B) (hC : IsClosed C)
    (hBC : B ∪ C = univ) (L : Triple X C ι κ) :
    excision hB hC hBC L.cls = (L.pull (KRel.incl B) fun _ h => h).cls :=
  pull_cls L _ _

end KRel

end Excision

end TopComb.KTheory
