module

public import TopComb.KTheory.Pull
public import Mathlib.Algebra.Module.Hom

@[expose] public section

/-!
# Relative K-groups by difference elements

For a subset `A` of a space `X`, a difference element `(p, q, v)` (Atiyah, *K-Theory*, §2.6;
Atiyah–Bott–Shapiro, *Clifford modules*, §7) consists of two continuous families of projections
`p`, `q` on `X` and a continuous family `v` of partial isometries on `A` from the range of `p` to
the range of `q` (`vᴴ v = p`, `v vᴴ = q` on `A`): two vector bundles on `X` with an isomorphism
over `A`. Two difference elements are isomorphic if there are isomorphisms of the bundles over `X`
compatible with the isomorphisms over `A`, and a difference element is trivial if its isomorphism
over `A` extends to an isomorphism over `X`. Block sum makes the classes modulo
`L ∼ L' ↔ L ⊕ E ≅ L' ⊕ E'` (`E`, `E'` trivial) a commutative monoid, and `K(X, A)` is its
Grothendieck group (on a normal space with closed `A` every element of the monoid is invertible,
`TopComb.KTheory.RelMonoid.exists_add_eq_zero` in `TopComb.KTheory.Excision`).

* `TopComb.KTheory.Triple`: difference elements with arbitrary finite index types;
* `TopComb.KTheory.KRel X A`: the relative group `K(X, A)`;
* `TopComb.KTheory.KRel.toK`: the homomorphism `K(X, A) → K(X)`, `[p, q, v] ↦ [p] - [q]`;
* `TopComb.KTheory.KRel.range_toK`: half-exactness, the range of `K(X, A) → K(X)` is the kernel
  of the restriction `K(X) → K(A)`;
* `TopComb.KTheory.KRel.pull`: pullback along maps of pairs;
* `TopComb.KTheory.KRel.instModule`: `K(X, A)` is a `K(X)`-module (tensor product of a bundle
  with a difference element), and `KRel.toK` is `K(X)`-linear (`KRel.toK_smul`).
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set Algebra
open scoped Kronecker ComplexOrder

section PartialIsometry

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem mul_eq_of_conjTranspose_mul_self {v : Matrix κ ι ℂ} {p : Matrix ι ι ℂ}
    (h : vᴴ * v = p) (hp : p * p = p) : v * p = v := by
  have hpsa : pᴴ = p := by rw [← h, conjTranspose_mul, conjTranspose_conjTranspose]
  have e : (v - v * p)ᴴ * (v - v * p) = 0 := by
    calc (v - v * p)ᴴ * (v - v * p) = vᴴ * v - vᴴ * v * p - pᴴ * (vᴴ * v) + pᴴ * (vᴴ * v) * p := by
          simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_assoc]
          abel
      _ = 0 := by rw [h, hpsa, hp, hp]; simp
  exact (sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp e)).symm

theorem mul_eq_of_mul_conjTranspose_self {v : Matrix κ ι ℂ} {q : Matrix κ κ ℂ}
    (h : v * vᴴ = q) (hq : q * q = q) : q * v = v := by
  have hqsa : qᴴ = q := by rw [← h, conjTranspose_mul, conjTranspose_conjTranspose]
  have := mul_eq_of_conjTranspose_mul_self (v := vᴴ) (p := q) (by rw [conjTranspose_conjTranspose,
    h]) hq
  rw [← conjTranspose_conjTranspose (q * v), conjTranspose_mul, hqsa, this,
    conjTranspose_conjTranspose]

/-- Conjugating a partial isometry `w : p → q` by partial isometries `s : p → p'`, `t : q → q'`
gives a partial isometry `t w sᴴ : p' → q'`. -/
theorem conj_partialIsometry {p : Matrix ι ι ℂ} {q : Matrix κ κ ℂ} {p' : Matrix ι' ι' ℂ}
    {q' : Matrix κ' κ' ℂ} {s : Matrix ι' ι ℂ} {t : Matrix κ' κ ℂ} {w : Matrix κ ι ℂ}
    (hp : p * p = p) (hq : q * q = q) (hs1 : sᴴ * s = p) (hs2 : s * sᴴ = p')
    (ht1 : tᴴ * t = q) (ht2 : t * tᴴ = q') (hw1 : wᴴ * w = p) (hw2 : w * wᴴ = q) :
    (t * w * sᴴ)ᴴ * (t * w * sᴴ) = p' ∧ (t * w * sᴴ) * (t * w * sᴴ)ᴴ = q' := by
  have hsp : s * p = s := mul_eq_of_conjTranspose_mul_self hs1 hp
  have htq : t * q = t := mul_eq_of_conjTranspose_mul_self ht1 hq
  have hqw : q * w = w := mul_eq_of_mul_conjTranspose_self hw2 hq
  have hwp : w * p = w := mul_eq_of_conjTranspose_mul_self hw1 hp
  constructor
  · calc (t * w * sᴴ)ᴴ * (t * w * sᴴ) = s * (wᴴ * (tᴴ * t) * w) * sᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = s * sᴴ := by rw [ht1, Matrix.mul_assoc wᴴ q w, hqw, hw1, hsp]
      _ = p' := hs2
  · calc (t * w * sᴴ) * (t * w * sᴴ)ᴴ = t * (w * (sᴴ * s) * wᴴ) * tᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = t * tᴴ := by rw [hs1, hwp, hw2, htq]
      _ = q' := ht2

/-- The composite of partial isometries `s : p → p'` and `s' : p' → p''`. -/
theorem comp_partialIsometry {ι'' : Type*} [Fintype ι''] {p : Matrix ι ι ℂ}
    {p' : Matrix ι' ι' ℂ} {p'' : Matrix ι'' ι'' ℂ} {s : Matrix ι' ι ℂ} {s' : Matrix ι'' ι' ℂ}
    (hp : p * p = p) (hp'' : p'' * p'' = p'') (hs1 : sᴴ * s = p) (hs2 : s * sᴴ = p')
    (hs1' : s'ᴴ * s' = p') (hs2' : s' * s'ᴴ = p'') :
    (s' * s)ᴴ * (s' * s) = p ∧ (s' * s) * (s' * s)ᴴ = p'' := by
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc s'ᴴ, hs1', ← hs2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs1, Matrix.mul_assoc, hs1, hp]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc s, hs2, ← hs1',
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs2', Matrix.mul_assoc, hs2', hp'']

end PartialIsometry

section Identities

variable {α : Type*} [CommMonoidWithZero α]
variable {ι κ ι' κ' ι'' κ'' : Type*}

theorem reindex_fromBlocks_comm (a : Matrix κ ι α) (b : Matrix κ' ι' α) :
    reindex (Equiv.sumComm κ κ') (Equiv.sumComm ι ι') (fromBlocks a 0 0 b) =
      fromBlocks b 0 0 a := by
  ext (i | i) (j | j) <;> simp [reindex_apply, fromBlocks]

theorem reindex_fromBlocks_assoc' (a : Matrix κ ι α) (b : Matrix κ' ι' α)
    (c : Matrix κ'' ι'' α) :
    reindex (Equiv.sumAssoc κ κ' κ'') (Equiv.sumAssoc ι ι' ι'')
        (fromBlocks (fromBlocks a 0 0 b) 0 0 c) = fromBlocks a 0 0 (fromBlocks b 0 0 c) := by
  ext (i | i | i) (j | j | j) <;> simp [reindex_apply, fromBlocks]

theorem reindex_fromBlocks_empty [IsEmpty ι'] [IsEmpty κ'] (a : Matrix κ ι α)
    (b : Matrix κ' ι' α) :
    reindex (Equiv.sumEmpty κ κ') (Equiv.sumEmpty ι ι') (fromBlocks a 0 0 b) = a := by
  ext i j
  simp [reindex_apply, fromBlocks]

theorem reindex_fromBlocks_kronecker' {μ ν : Type*} (a : Matrix κ ι α) (b : Matrix κ' ι' α)
    (c : Matrix ν μ α) :
    reindex (Equiv.sumProdDistrib κ κ' ν) (Equiv.sumProdDistrib ι ι' μ)
        (fromBlocks a 0 0 b ⊗ₖ c) = fromBlocks (a ⊗ₖ c) 0 0 (b ⊗ₖ c) := by
  ext (⟨i, k⟩ | ⟨i, k⟩) (⟨j, l⟩ | ⟨j, l⟩) <;> simp [reindex_apply, fromBlocks]

theorem reindex_kronecker_fromBlocks {μ ν : Type*} (c : Matrix ν μ α) (a : Matrix κ ι α)
    (b : Matrix κ' ι' α) :
    reindex (Equiv.prodSumDistrib ν κ κ') (Equiv.prodSumDistrib μ ι ι')
        (c ⊗ₖ fromBlocks a 0 0 b) = fromBlocks (c ⊗ₖ a) 0 0 (c ⊗ₖ b) := by
  ext (⟨k, i⟩ | ⟨k, i⟩) (⟨l, j⟩ | ⟨l, j⟩) <;> simp [reindex_apply, fromBlocks]

theorem reindex_one_kronecker' (a : Matrix κ ι α) :
    reindex (Equiv.uniqueProd κ (Fin 1)) (Equiv.uniqueProd ι (Fin 1))
      ((1 : Matrix (Fin 1) (Fin 1) α) ⊗ₖ a) = a := by
  ext i j
  simp [reindex_apply]

end Identities

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- A difference element on `(X, A)` (Atiyah, *K-Theory*, §2.6): continuous families of
projections `p`, `q` on `X` and a continuous family `v` on `A` of partial isometries from the
range of `p` to the range of `q`. -/
structure Triple (X : Type*) [TopologicalSpace X] (A : Set X) (ι κ : Type*) [Fintype ι]
    [Fintype κ] where
  /-- The first family of projections. -/
  p : X → Matrix ι ι ℂ
  /-- The second family of projections. -/
  q : X → Matrix κ κ ℂ
  /-- The isomorphism over `A`. -/
  v : A → Matrix κ ι ℂ
  continuous_p : Continuous p
  continuous_q : Continuous q
  continuous_v : Continuous v
  p_mul_self : ∀ x, p x * p x = p x
  p_conjTranspose : ∀ x, (p x)ᴴ = p x
  q_mul_self : ∀ x, q x * q x = q x
  q_conjTranspose : ∀ x, (q x)ᴴ = q x
  v_left : ∀ a : A, (v a)ᴴ * v a = p a
  v_right : ∀ a : A, v a * (v a)ᴴ = q a

namespace Triple

variable {ι κ ι' κ' ι'' κ'' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  [Fintype ι''] [Fintype κ'']

theorem ext {L L' : Triple X A ι κ} (hp : ∀ x, L.p x = L'.p x) (hq : ∀ x, L.q x = L'.q x)
    (hv : ∀ a, L.v a = L'.v a) : L = L' := by
  cases L; cases L'
  simp only [mk.injEq]
  exact ⟨funext hp, funext hq, funext hv⟩

/-- Isomorphism of difference elements: partial isometries `s : p → p'`, `t : q → q'` over `X`
with `v' s = t v` over `A`. -/
def Iso (L : Triple X A ι κ) (L' : Triple X A ι' κ') : Prop :=
  ∃ s : X → Matrix ι' ι ℂ, ∃ t : X → Matrix κ' κ ℂ, Continuous s ∧ Continuous t ∧
    (∀ x, (s x)ᴴ * s x = L.p x) ∧ (∀ x, s x * (s x)ᴴ = L'.p x) ∧
    (∀ x, (t x)ᴴ * t x = L.q x) ∧ (∀ x, t x * (t x)ᴴ = L'.q x) ∧
    ∀ a : A, L'.v a * s a = t a * L.v a

/-- A difference element is trivial if its isomorphism over `A` extends to `X`. -/
def IsTrivial (L : Triple X A ι κ) : Prop :=
  ∃ w : X → Matrix κ ι ℂ, Continuous w ∧ (∀ x, (w x)ᴴ * w x = L.p x) ∧
    (∀ x, w x * (w x)ᴴ = L.q x) ∧ ∀ a : A, w a = L.v a

theorem v_mul_p (L : Triple X A ι κ) (a : A) : L.v a * L.p a = L.v a :=
  mul_eq_of_conjTranspose_mul_self (L.v_left a) (L.p_mul_self a)

theorem q_mul_v (L : Triple X A ι κ) (a : A) : L.q a * L.v a = L.v a :=
  mul_eq_of_mul_conjTranspose_self (L.v_right a) (L.q_mul_self a)

namespace Iso

theorem refl (L : Triple X A ι κ) : L.Iso L :=
  ⟨L.p, L.q, L.continuous_p, L.continuous_q, fun x => by rw [L.p_conjTranspose, L.p_mul_self],
    fun x => by rw [L.p_conjTranspose, L.p_mul_self],
    fun x => by rw [L.q_conjTranspose, L.q_mul_self],
    fun x => by rw [L.q_conjTranspose, L.q_mul_self], fun a => by rw [v_mul_p, q_mul_v]⟩

theorem of_eq {L L' : Triple X A ι κ} (h : L = L') : L.Iso L' := h ▸ refl L

theorem symm {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.Iso L') : L'.Iso L := by
  obtain ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, hc⟩ := h
  refine ⟨fun x => (s x)ᴴ, fun x => (t x)ᴴ, hs.matrix_conjTranspose, ht.matrix_conjTranspose,
    fun x => by rw [conjTranspose_conjTranspose, hs2], fun x => by
      rw [conjTranspose_conjTranspose, hs1],
    fun x => by rw [conjTranspose_conjTranspose, ht2], fun x => by
      rw [conjTranspose_conjTranspose, ht1], fun a => ?_⟩
  have hsp : s a * (s a)ᴴ * s a = s a := by
    rw [hs2]; exact mul_eq_of_mul_conjTranspose_self (hs2 a) (L'.p_mul_self a)
  calc L.v a * (s a)ᴴ = (t a)ᴴ * t a * L.v a * (s a)ᴴ := by rw [ht1, q_mul_v]
    _ = (t a)ᴴ * (L'.v a * s a) * (s a)ᴴ := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = (t a)ᴴ * L'.v a := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hs2, v_mul_p]

theorem trans {L : Triple X A ι κ} {L' : Triple X A ι' κ'} {L'' : Triple X A ι'' κ''}
    (h : L.Iso L') (h' : L'.Iso L'') : L.Iso L'' := by
  obtain ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, hc⟩ := h
  obtain ⟨s', t', hs', ht', hs1', hs2', ht1', ht2', hc'⟩ := h'
  have es x := comp_partialIsometry (L.p_mul_self x) (L''.p_mul_self x) (hs1 x) (hs2 x)
    (hs1' x) (hs2' x)
  have et x := comp_partialIsometry (L.q_mul_self x) (L''.q_mul_self x) (ht1 x) (ht2 x)
    (ht1' x) (ht2' x)
  refine ⟨fun x => s' x * s x, fun x => t' x * t x, hs'.matrix_mul hs, ht'.matrix_mul ht,
    fun x => (es x).1, fun x => (es x).2, fun x => (et x).1, fun x => (et x).2, fun a => ?_⟩
  rw [← Matrix.mul_assoc, hc', Matrix.mul_assoc, hc, Matrix.mul_assoc]

end Iso

theorem IsTrivial.of_iso {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (hL : L.IsTrivial)
    (h : L.Iso L') : L'.IsTrivial := by
  obtain ⟨w, hw, hw1, hw2, hwA⟩ := hL
  obtain ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, hc⟩ := h
  have e x := conj_partialIsometry (L.p_mul_self x) (L.q_mul_self x) (hs1 x) (hs2 x) (ht1 x)
    (ht2 x) (hw1 x) (hw2 x)
  refine ⟨fun x => t x * w x * (s x)ᴴ, (ht.matrix_mul hw).matrix_mul hs.matrix_conjTranspose,
    fun x => (e x).1, fun x => (e x).2, fun a => ?_⟩
  show t a * w a * (s a)ᴴ = L'.v a
  rw [hwA, ← hc, Matrix.mul_assoc, hs2, v_mul_p]

/-- Transport of a difference element along partial isometries `s : p → p'`, `t : q → q'`. -/
def transport (L : Triple X A ι κ) (p' : X → Matrix ι' ι' ℂ) (q' : X → Matrix κ' κ' ℂ)
    (s : X → Matrix ι' ι ℂ) (t : X → Matrix κ' κ ℂ) (hs : Continuous s) (ht : Continuous t)
    (hs1 : ∀ x, (s x)ᴴ * s x = L.p x) (hs2 : ∀ x, s x * (s x)ᴴ = p' x)
    (ht1 : ∀ x, (t x)ᴴ * t x = L.q x) (ht2 : ∀ x, t x * (t x)ᴴ = q' x) : Triple X A ι' κ' where
  p := p'
  q := q'
  v a := t a * L.v a * (s a)ᴴ
  continuous_p := by
    rw [show p' = fun x => s x * (s x)ᴴ from funext fun x => (hs2 x).symm]
    exact hs.matrix_mul hs.matrix_conjTranspose
  continuous_q := by
    rw [show q' = fun x => t x * (t x)ᴴ from funext fun x => (ht2 x).symm]
    exact ht.matrix_mul ht.matrix_conjTranspose
  continuous_v := ((ht.comp continuous_subtype_val).matrix_mul L.continuous_v).matrix_mul
    (hs.comp continuous_subtype_val).matrix_conjTranspose
  p_mul_self x := by
    rw [← hs2, Matrix.mul_assoc, ← Matrix.mul_assoc (s x)ᴴ, hs1, ← Matrix.mul_assoc,
      mul_eq_of_conjTranspose_mul_self (hs1 x) (L.p_mul_self x)]
  p_conjTranspose x := by rw [← hs2, conjTranspose_mul, conjTranspose_conjTranspose]
  q_mul_self x := by
    rw [← ht2, Matrix.mul_assoc, ← Matrix.mul_assoc (t x)ᴴ, ht1, ← Matrix.mul_assoc,
      mul_eq_of_conjTranspose_mul_self (ht1 x) (L.q_mul_self x)]
  q_conjTranspose x := by rw [← ht2, conjTranspose_mul, conjTranspose_conjTranspose]
  v_left a := (conj_partialIsometry (L.p_mul_self a) (L.q_mul_self a) (hs1 a) (hs2 a) (ht1 a)
    (ht2 a) (L.v_left a) (L.v_right a)).1
  v_right a := (conj_partialIsometry (L.p_mul_self a) (L.q_mul_self a) (hs1 a) (hs2 a) (ht1 a)
    (ht2 a) (L.v_left a) (L.v_right a)).2

theorem iso_transport (L : Triple X A ι κ) (p' : X → Matrix ι' ι' ℂ) (q' : X → Matrix κ' κ' ℂ)
    (s : X → Matrix ι' ι ℂ) (t : X → Matrix κ' κ ℂ) (hs : Continuous s) (ht : Continuous t)
    (hs1 : ∀ x, (s x)ᴴ * s x = L.p x) (hs2 : ∀ x, s x * (s x)ᴴ = p' x)
    (ht1 : ∀ x, (t x)ᴴ * t x = L.q x) (ht2 : ∀ x, t x * (t x)ᴴ = q' x) :
    L.Iso (L.transport p' q' s t hs ht hs1 hs2 ht1 ht2) :=
  ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, fun a => by
    show t a * L.v a * (s a)ᴴ * s a = t a * L.v a
    rw [Matrix.mul_assoc, hs1, Matrix.mul_assoc, v_mul_p]⟩

variable {μ ν μ' ν' : Type*} [Fintype μ] [Fintype ν] [Fintype μ'] [Fintype ν']

/-- The block sum of difference elements. -/
def sum (L : Triple X A ι κ) (L' : Triple X A ι' κ') : Triple X A (ι ⊕ ι') (κ ⊕ κ') where
  p x := fromBlocks (L.p x) 0 0 (L'.p x)
  q x := fromBlocks (L.q x) 0 0 (L'.q x)
  v a := fromBlocks (L.v a) 0 0 (L'.v a)
  continuous_p := Continuous.matrix_fromBlocks L.continuous_p continuous_const continuous_const
    L'.continuous_p
  continuous_q := Continuous.matrix_fromBlocks L.continuous_q continuous_const continuous_const
    L'.continuous_q
  continuous_v := Continuous.matrix_fromBlocks L.continuous_v continuous_const continuous_const
    L'.continuous_v
  p_mul_self x := by rw [fromBlocks_multiply]; simp [L.p_mul_self, L'.p_mul_self]
  p_conjTranspose x := by
    rw [fromBlocks_conjTranspose]; simp [L.p_conjTranspose, L'.p_conjTranspose]
  q_mul_self x := by rw [fromBlocks_multiply]; simp [L.q_mul_self, L'.q_mul_self]
  q_conjTranspose x := by
    rw [fromBlocks_conjTranspose]; simp [L.q_conjTranspose, L'.q_conjTranspose]
  v_left a := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [L.v_left, L'.v_left]
  v_right a := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [L.v_right, L'.v_right]

theorem Iso.sum {L₁ : Triple X A ι κ} {L₁' : Triple X A ι' κ'} {L₂ : Triple X A μ ν}
    {L₂' : Triple X A μ' ν'} (h₁ : L₁.Iso L₁') (h₂ : L₂.Iso L₂') :
    (L₁.sum L₂).Iso (L₁'.sum L₂') := by
  obtain ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, hc⟩ := h₁
  obtain ⟨s', t', hs', ht', hs1', hs2', ht1', ht2', hc'⟩ := h₂
  refine ⟨fun x => fromBlocks (s x) 0 0 (s' x), fun x => fromBlocks (t x) 0 0 (t' x),
    Continuous.matrix_fromBlocks hs continuous_const continuous_const hs',
    Continuous.matrix_fromBlocks ht continuous_const continuous_const ht', fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun a => ?_⟩
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [hs1 x, hs1' x]; rfl
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [hs2 x, hs2' x]; rfl
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [ht1 x, ht1' x]; rfl
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [ht2 x, ht2' x]; rfl
  · show fromBlocks _ 0 0 _ * fromBlocks _ 0 0 _ = fromBlocks _ 0 0 _ * fromBlocks _ 0 0 _
    rw [fromBlocks_multiply, fromBlocks_multiply]; simp [hc a, hc' a]

theorem IsTrivial.sum {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.IsTrivial)
    (h' : L'.IsTrivial) : (L.sum L').IsTrivial := by
  obtain ⟨w, hw, hw1, hw2, hwA⟩ := h
  obtain ⟨w', hw', hw1', hw2', hwA'⟩ := h'
  refine ⟨fun x => fromBlocks (w x) 0 0 (w' x),
    Continuous.matrix_fromBlocks hw continuous_const continuous_const hw', fun x => ?_,
    fun x => ?_, fun a => ?_⟩
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [hw1 x, hw1' x]; rfl
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [hw2 x, hw2' x]; rfl
  · simp [hwA a, hwA' a]; rfl

/-- Reindexing a difference element along bijections of the index types. -/
def reindex (L : Triple X A ι κ) (e : ι ≃ ι') (e' : κ ≃ κ') : Triple X A ι' κ' where
  p x := Matrix.reindex e e (L.p x)
  q x := Matrix.reindex e' e' (L.q x)
  v a := Matrix.reindex e' e (L.v a)
  continuous_p := L.continuous_p.matrix_reindex e e
  continuous_q := L.continuous_q.matrix_reindex e' e'
  continuous_v := L.continuous_v.matrix_reindex e' e
  p_mul_self x := by simp [reindex_apply, L.p_mul_self]
  p_conjTranspose x := by simp [reindex_apply, L.p_conjTranspose]
  q_mul_self x := by simp [reindex_apply, L.q_mul_self]
  q_conjTranspose x := by simp [reindex_apply, L.q_conjTranspose]
  v_left a := by simp [reindex_apply, conjTranspose_submatrix, L.v_left]
  v_right a := by simp [reindex_apply, conjTranspose_submatrix, L.v_right]

theorem iso_reindex (L : Triple X A ι κ) (e : ι ≃ ι') (e' : κ ≃ κ') : L.Iso (L.reindex e e') := by
  refine ⟨fun x => (L.p x).submatrix e.symm id, fun x => (L.q x).submatrix e'.symm id,
    L.continuous_p.matrix_submatrix _ _, L.continuous_q.matrix_submatrix _ _, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun a => ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id, L.p_conjTranspose,
      L.p_mul_self]
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      L.p_conjTranspose, L.p_mul_self]
    rfl
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id, L.q_conjTranspose,
      L.q_mul_self]
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      L.q_conjTranspose, L.q_mul_self]
    rfl
  · show (L.v a).submatrix e'.symm e.symm * (L.p a).submatrix e.symm id =
      (L.q a).submatrix e'.symm id * L.v a
    conv_rhs => rw [← submatrix_id_id (L.v a)]
    rw [submatrix_mul_equiv, ← submatrix_mul _ _ _ _ _ Function.bijective_id, v_mul_p, q_mul_v]

theorem iso_of_reindex_eq {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (e : ι ≃ ι') (e' : κ ≃ κ')
    (h : L.reindex e e' = L') : L.Iso L' := h ▸ L.iso_reindex e e'

/-- The difference element with the roles of `p` and `q` exchanged. -/
def neg (L : Triple X A ι κ) : Triple X A κ ι where
  p := L.q
  q := L.p
  v a := (L.v a)ᴴ
  continuous_p := L.continuous_q
  continuous_q := L.continuous_p
  continuous_v := L.continuous_v.matrix_conjTranspose
  p_mul_self := L.q_mul_self
  p_conjTranspose := L.q_conjTranspose
  q_mul_self := L.p_mul_self
  q_conjTranspose := L.p_conjTranspose
  v_left a := by rw [conjTranspose_conjTranspose, L.v_right]
  v_right a := by rw [conjTranspose_conjTranspose, L.v_left]

theorem Iso.neg {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.Iso L') :
    L.neg.Iso L'.neg := by
  obtain ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, hc⟩ := h
  refine ⟨t, s, ht, hs, ht1, ht2, hs1, hs2, fun a => ?_⟩
  show (L'.v a)ᴴ * t a = s a * (L.v a)ᴴ
  have e : L.v a * (s a)ᴴ = (t a)ᴴ * L'.v a := by
    calc L.v a * (s a)ᴴ = (t a)ᴴ * t a * L.v a * (s a)ᴴ := by rw [ht1, q_mul_v]
      _ = (t a)ᴴ * (L'.v a * s a) * (s a)ᴴ := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = (t a)ᴴ * L'.v a := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hs2, v_mul_p]
  rw [← conjTranspose_conjTranspose (s a * (L.v a)ᴴ), conjTranspose_mul,
    conjTranspose_conjTranspose, e, conjTranspose_mul, conjTranspose_conjTranspose]

theorem IsTrivial.neg {L : Triple X A ι κ} (h : L.IsTrivial) : L.neg.IsTrivial := by
  obtain ⟨w, hw, hw1, hw2, hwA⟩ := h
  exact ⟨fun x => (w x)ᴴ, hw.matrix_conjTranspose,
    fun x => by rw [conjTranspose_conjTranspose]; exact hw2 x,
    fun x => by rw [conjTranspose_conjTranspose]; exact hw1 x, fun a => by
      show (w a)ᴴ = (L.v a)ᴴ
      rw [hwA]⟩

theorem sum_neg (L : Triple X A ι κ) (L' : Triple X A ι' κ') :
    (L.sum L').neg = L.neg.sum L'.neg :=
  ext (fun _ => rfl) (fun _ => rfl) fun a => by
    show (fromBlocks _ 0 0 _)ᴴ = fromBlocks _ 0 0 _
    rw [fromBlocks_conjTranspose]; simp [neg]

/-- The pullback of a difference element along a map of pairs. -/
def pull (L : Triple X A ι κ) (f : C(Y, X)) (hf : ∀ y ∈ B, f y ∈ A) : Triple Y B ι κ where
  p y := L.p (f y)
  q y := L.q (f y)
  v b := L.v ⟨f b, hf b b.2⟩
  continuous_p := L.continuous_p.comp f.continuous
  continuous_q := L.continuous_q.comp f.continuous
  continuous_v := L.continuous_v.comp ((f.continuous.comp continuous_subtype_val).subtype_mk _)
  p_mul_self y := L.p_mul_self (f y)
  p_conjTranspose y := L.p_conjTranspose (f y)
  q_mul_self y := L.q_mul_self (f y)
  q_conjTranspose y := L.q_conjTranspose (f y)
  v_left _ := L.v_left _
  v_right _ := L.v_right _

theorem Iso.pull {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.Iso L') (f : C(Y, X))
    (hf : ∀ y ∈ B, f y ∈ A) : (L.pull f hf).Iso (L'.pull f hf) := by
  obtain ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, hc⟩ := h
  exact ⟨fun y => s (f y), fun y => t (f y), hs.comp f.continuous, ht.comp f.continuous,
    fun y => hs1 (f y), fun y => hs2 (f y), fun y => ht1 (f y), fun y => ht2 (f y),
    fun b => hc ⟨f b, hf b b.2⟩⟩

theorem IsTrivial.pull {L : Triple X A ι κ} (h : L.IsTrivial) (f : C(Y, X))
    (hf : ∀ y ∈ B, f y ∈ A) : (L.pull f hf).IsTrivial := by
  obtain ⟨w, hw, hw1, hw2, hwA⟩ := h
  exact ⟨fun y => w (f y), hw.comp f.continuous, fun y => hw1 (f y), fun y => hw2 (f y),
    fun b => hwA ⟨f b, hf b b.2⟩⟩

theorem sum_pull (L : Triple X A ι κ) (L' : Triple X A ι' κ') (f : C(Y, X))
    (hf : ∀ y ∈ B, f y ∈ A) : (L.sum L').pull f hf = (L.pull f hf).sum (L'.pull f hf) := rfl

theorem reindex_pull (L : Triple X A ι κ) (e : ι ≃ ι') (e' : κ ≃ κ') (f : C(Y, X))
    (hf : ∀ y ∈ B, f y ∈ A) : (L.reindex e e').pull f hf = (L.pull f hf).reindex e e' := rfl

theorem neg_pull (L : Triple X A ι κ) (f : C(Y, X)) (hf : ∀ y ∈ B, f y ∈ A) :
    L.neg.pull f hf = (L.pull f hf).neg := rfl

/-- The tensor product of difference elements. -/
def prod (L : Triple X A ι κ) (L' : Triple X A ι' κ') : Triple X A (ι × ι') (κ × κ') where
  p x := L.p x ⊗ₖ L'.p x
  q x := L.q x ⊗ₖ L'.q x
  v a := L.v a ⊗ₖ L'.v a
  continuous_p := MvNEquiv.continuous_kronecker L.continuous_p L'.continuous_p
  continuous_q := MvNEquiv.continuous_kronecker L.continuous_q L'.continuous_q
  continuous_v := MvNEquiv.continuous_kronecker L.continuous_v L'.continuous_v
  p_mul_self x := by rw [← mul_kronecker_mul, L.p_mul_self, L'.p_mul_self]
  p_conjTranspose x := by rw [conjTranspose_kronecker, L.p_conjTranspose, L'.p_conjTranspose]
  q_mul_self x := by rw [← mul_kronecker_mul, L.q_mul_self, L'.q_mul_self]
  q_conjTranspose x := by rw [conjTranspose_kronecker, L.q_conjTranspose, L'.q_conjTranspose]
  v_left a := by rw [conjTranspose_kronecker, ← mul_kronecker_mul, L.v_left, L'.v_left]
  v_right a := by rw [conjTranspose_kronecker, ← mul_kronecker_mul, L.v_right, L'.v_right]

theorem Iso.prod {L₁ : Triple X A ι κ} {L₁' : Triple X A ι' κ'} {L₂ : Triple X A μ ν}
    {L₂' : Triple X A μ' ν'} (h₁ : L₁.Iso L₁') (h₂ : L₂.Iso L₂') :
    (L₁.prod L₂).Iso (L₁'.prod L₂') := by
  obtain ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, hc⟩ := h₁
  obtain ⟨s', t', hs', ht', hs1', hs2', ht1', ht2', hc'⟩ := h₂
  refine ⟨fun x => s x ⊗ₖ s' x, fun x => t x ⊗ₖ t' x, MvNEquiv.continuous_kronecker hs hs',
    MvNEquiv.continuous_kronecker ht ht', fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun a => ?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hs1, hs1']; rfl
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hs2, hs2']; rfl
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, ht1, ht1']; rfl
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, ht2, ht2']; rfl
  · show _ ⊗ₖ _ * _ ⊗ₖ _ = _ ⊗ₖ _ * _ ⊗ₖ _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hc, hc']

theorem IsTrivial.prod {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.IsTrivial)
    (h' : L'.IsTrivial) : (L.prod L').IsTrivial := by
  obtain ⟨w, hw, hw1, hw2, hwA⟩ := h
  obtain ⟨w', hw', hw1', hw2', hwA'⟩ := h'
  refine ⟨fun x => w x ⊗ₖ w' x, MvNEquiv.continuous_kronecker hw hw', fun x => ?_, fun x => ?_,
    fun a => ?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hw1, hw1']; rfl
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hw2, hw2']; rfl
  · show w a ⊗ₖ w' a = L.v a ⊗ₖ L'.v a
    rw [hwA, hwA']

theorem prod_pull (L : Triple X A ι κ) (L' : Triple X A ι' κ') (f : C(Y, X))
    (hf : ∀ y ∈ B, f y ∈ A) : (L.prod L').pull f hf = (L.pull f hf).prod (L'.pull f hf) := rfl

/-- The zero difference element. -/
def zero (X : Type*) [TopologicalSpace X] (A : Set X) : Triple X A (Fin 0) (Fin 0) where
  p _ := 0
  q _ := 0
  v _ := 0
  continuous_p := continuous_const
  continuous_q := continuous_const
  continuous_v := continuous_const
  p_mul_self _ := by simp
  p_conjTranspose _ := by simp
  q_mul_self _ := by simp
  q_conjTranspose _ := by simp
  v_left _ := by simp
  v_right _ := by simp

theorem isTrivial_zero : (zero X A).IsTrivial :=
  ⟨fun _ => 0, continuous_const, fun _ => by simp [zero], fun _ => by simp [zero],
    fun _ => rfl⟩

/-- Difference elements of size zero are isomorphic. -/
theorem iso_of_isEmpty [IsEmpty ι] [IsEmpty κ] [IsEmpty ι'] [IsEmpty κ'] (L : Triple X A ι κ)
    (L' : Triple X A ι' κ') : L.Iso L' :=
  ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩

theorem iso_sum_comm (L : Triple X A ι κ) (L' : Triple X A ι' κ') :
    (L.sum L').Iso (L'.sum L) :=
  iso_of_reindex_eq (Equiv.sumComm _ _) (Equiv.sumComm _ _) <|
    ext (fun _ => reindex_fromBlocks_comm _ _) (fun _ => reindex_fromBlocks_comm _ _)
      fun _ => reindex_fromBlocks_comm _ _

theorem iso_sum_assoc (L : Triple X A ι κ) (L' : Triple X A ι' κ') (L'' : Triple X A μ ν) :
    ((L.sum L').sum L'').Iso (L.sum (L'.sum L'')) :=
  iso_of_reindex_eq (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) <|
    ext (fun _ => reindex_fromBlocks_assoc' _ _ _) (fun _ => reindex_fromBlocks_assoc' _ _ _)
      fun _ => reindex_fromBlocks_assoc' _ _ _

theorem iso_sum_zero (L : Triple X A ι κ) : (L.sum (zero X A)).Iso L :=
  iso_of_reindex_eq (Equiv.sumEmpty _ _) (Equiv.sumEmpty _ _) <|
    ext (fun _ => reindex_fromBlocks_empty _ _) (fun _ => reindex_fromBlocks_empty _ _)
      fun _ => reindex_fromBlocks_empty _ _

theorem iso_zero_sum (L : Triple X A ι κ) : ((zero X A).sum L).Iso L :=
  (iso_sum_comm _ _).trans (iso_sum_zero L)

/-- The interchange `(L₁ ⊕ L₂) ⊕ (L₃ ⊕ L₄) ≅ (L₁ ⊕ L₃) ⊕ (L₂ ⊕ L₄)`. -/
theorem iso_sum_sum_sum_sum (L₁ : Triple X A ι κ) (L₂ : Triple X A ι' κ') (L₃ : Triple X A μ ν)
    (L₄ : Triple X A μ' ν') : ((L₁.sum L₂).sum (L₃.sum L₄)).Iso ((L₁.sum L₃).sum (L₂.sum L₄)) :=
  (iso_sum_assoc _ _ _).trans <| (Iso.refl L₁).sum ((iso_sum_assoc _ _ _).symm.trans <|
    (((iso_sum_comm _ _).sum (Iso.refl L₄)).trans (iso_sum_assoc _ _ _))) |>.trans
      (iso_sum_assoc _ _ _).symm

theorem iso_prod_sum (L : Triple X A ι κ) (L' : Triple X A ι' κ') (L'' : Triple X A μ ν) :
    ((L.sum L').prod L'').Iso ((L.prod L'').sum (L'.prod L'')) :=
  iso_of_reindex_eq (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) <|
    ext (fun _ => reindex_fromBlocks_kronecker' _ _ _)
      (fun _ => reindex_fromBlocks_kronecker' _ _ _) fun _ => reindex_fromBlocks_kronecker' _ _ _

theorem iso_prod_sum' (L : Triple X A ι κ) (L' : Triple X A ι' κ') (L'' : Triple X A μ ν) :
    (L''.prod (L.sum L')).Iso ((L''.prod L).sum (L''.prod L')) :=
  iso_of_reindex_eq (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _) <|
    ext (fun _ => reindex_kronecker_fromBlocks _ _ _)
      (fun _ => reindex_kronecker_fromBlocks _ _ _) fun _ => reindex_kronecker_fromBlocks _ _ _

theorem iso_prod_assoc (L : Triple X A ι κ) (L' : Triple X A ι' κ') (L'' : Triple X A μ ν) :
    ((L.prod L').prod L'').Iso (L.prod (L'.prod L'')) :=
  iso_of_reindex_eq (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) <|
    ext (fun _ => kronecker_assoc _ _ _) (fun _ => kronecker_assoc _ _ _)
      fun _ => kronecker_assoc _ _ _

theorem Iso.reindex_left {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.Iso L')
    (e : ι ≃ μ) (e' : κ ≃ ν) : (L.reindex e e').Iso L' :=
  (L.iso_reindex e e').symm.trans h

theorem Iso.reindex_right {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.Iso L')
    (e : ι' ≃ μ) (e' : κ' ≃ ν) : L.Iso (L'.reindex e e') :=
  h.trans (L'.iso_reindex e e')

/-- The difference element `(P, P, P|_A)` of a family of projections. -/
def ofProj {k : ℕ} (P : Proj X k) : Triple X A (Fin k) (Fin k) where
  p := P
  q := P
  v a := P a
  continuous_p := P.continuous
  continuous_q := P.continuous
  continuous_v := P.continuous.comp continuous_subtype_val
  p_mul_self := P.mul_self
  p_conjTranspose := P.conjTranspose_eq
  q_mul_self := P.mul_self
  q_conjTranspose := P.conjTranspose_eq
  v_left a := by rw [P.conjTranspose_eq, P.mul_self]
  v_right a := by rw [P.conjTranspose_eq, P.mul_self]

theorem isTrivial_ofProj {k : ℕ} (P : Proj X k) : (ofProj (A := A) P).IsTrivial :=
  ⟨P, P.continuous, fun x => by rw [P.conjTranspose_eq, P.mul_self]; rfl,
    fun x => by rw [P.conjTranspose_eq, P.mul_self]; rfl, fun _ => rfl⟩

theorem iso_ofProj {k l : ℕ} {P : Proj X k} {Q : Proj X l} (h : MvNEquiv P Q) :
    (ofProj (A := A) P).Iso (ofProj (A := A) Q) := by
  obtain ⟨hp, hq, u, hu, h1, h2⟩ := h
  refine ⟨u, u, hu, hu, h1, h2, h1, h2, fun a => ?_⟩
  show Q a * u a = u a * P a
  rw [mul_eq_of_conjTranspose_mul_self (h1 a) (hp a), mul_eq_of_mul_conjTranspose_self (h2 a)
    (hq a)]

theorem ofProj_blockSum {k l : ℕ} (P : Proj X k) (Q : Proj X l) :
    ofProj (A := A) (P.blockSum Q) =
      ((ofProj P).sum (ofProj Q)).reindex finSumFinEquiv finSumFinEquiv :=
  ext (fun _ => rfl) (fun _ => rfl) fun _ => rfl

theorem ofProj_kron {k l : ℕ} (P : Proj X k) (Q : Proj X l) :
    ofProj (A := A) (P.kron Q) =
      ((ofProj P).prod (ofProj Q)).reindex finProdFinEquiv finProdFinEquiv :=
  ext (fun _ => rfl) (fun _ => rfl) fun _ => rfl

theorem iso_ofProj_one_prod (L : Triple X A ι κ) : ((ofProj (Proj.one X 1)).prod L).Iso L :=
  iso_of_reindex_eq (Equiv.uniqueProd _ _) (Equiv.uniqueProd _ _) <|
    ext (fun _ => reindex_one_kronecker' _) (fun _ => reindex_one_kronecker' _)
      fun _ => reindex_one_kronecker' _

end Triple

/-- Difference elements with index types `Fin n`, `Fin m`. -/
def RelObj (X : Type*) [TopologicalSpace X] (A : Set X) : Type _ :=
  Σ nm : ℕ × ℕ, Triple X A (Fin nm.1) (Fin nm.2)

namespace RelObj

/-- A difference element with standard index types, as an element of `RelObj`. -/
def mk {n m : ℕ} (L : Triple X A (Fin n) (Fin m)) : RelObj X A := ⟨(n, m), L⟩

/-- Stable equivalence of difference elements: `L ⊕ E ≅ L' ⊕ E'` with `E`, `E'` trivial. -/
def Rel (L L' : RelObj X A) : Prop :=
  ∃ E E' : RelObj X A, E.2.IsTrivial ∧ E'.2.IsTrivial ∧ (L.2.sum E.2).Iso (L'.2.sum E'.2)

instance : Zero (RelObj X A) := ⟨mk (Triple.zero X A)⟩

instance : Add (RelObj X A) :=
  ⟨fun L L' => mk ((L.2.sum L'.2).reindex finSumFinEquiv finSumFinEquiv)⟩

theorem zero_snd : (0 : RelObj X A).2 = Triple.zero X A := rfl

theorem iso_add (L L' : RelObj X A) : (L + L').2.Iso (L.2.sum L'.2) :=
  (Triple.iso_reindex _ _ _).symm

theorem isTrivial_add {L L' : RelObj X A} (h : L.2.IsTrivial) (h' : L'.2.IsTrivial) :
    (L + L').2.IsTrivial :=
  (h.sum h').of_iso (iso_add L L').symm

theorem Rel.of_iso {L L' : RelObj X A} (h : L.2.Iso L'.2) : Rel L L' :=
  ⟨0, 0, Triple.isTrivial_zero, Triple.isTrivial_zero,
    (Triple.iso_sum_zero _).trans (h.trans (Triple.iso_sum_zero _).symm)⟩

theorem Rel.refl (L : RelObj X A) : Rel L L := Rel.of_iso (Triple.Iso.refl _)

theorem Rel.symm {L L' : RelObj X A} (h : Rel L L') : Rel L' L := by
  obtain ⟨E, E', hE, hE', h⟩ := h
  exact ⟨E', E, hE', hE, h.symm⟩

theorem Rel.trans {L L' L'' : RelObj X A} (h : Rel L L') (h' : Rel L' L'') : Rel L L'' := by
  obtain ⟨E, E', hE, hE', h⟩ := h
  obtain ⟨F, F', hF, hF', h'⟩ := h'
  refine ⟨E + F, F' + E', isTrivial_add hE hF, isTrivial_add hF' hE', ?_⟩
  refine ((Triple.Iso.refl _).sum (iso_add E F)).trans ?_
  refine (Triple.iso_sum_assoc _ _ _).symm.trans ?_
  refine (h.sum (Triple.Iso.refl _)).trans ?_
  refine (Triple.iso_sum_assoc _ _ _).trans ?_
  refine ((Triple.Iso.refl _).sum (Triple.iso_sum_comm _ _)).trans ?_
  refine (Triple.iso_sum_assoc _ _ _).symm.trans ?_
  refine (h'.sum (Triple.Iso.refl _)).trans ?_
  refine (Triple.iso_sum_assoc _ _ _).trans ?_
  exact (Triple.Iso.refl _).sum (iso_add F' E').symm

theorem Rel.add {L₁ L₁' L₂ L₂' : RelObj X A} (h₁ : Rel L₁ L₁') (h₂ : Rel L₂ L₂') :
    Rel (L₁ + L₂) (L₁' + L₂') := by
  obtain ⟨E₁, E₁', hE₁, hE₁', h₁⟩ := h₁
  obtain ⟨E₂, E₂', hE₂, hE₂', h₂⟩ := h₂
  refine ⟨E₁ + E₂, E₁' + E₂', isTrivial_add hE₁ hE₂, isTrivial_add hE₁' hE₂', ?_⟩
  refine ((iso_add _ _).sum (iso_add _ _)).trans ?_
  refine (Triple.iso_sum_sum_sum_sum _ _ _ _).trans ?_
  refine (h₁.sum h₂).trans ?_
  refine (Triple.iso_sum_sum_sum_sum _ _ _ _).trans ?_
  exact ((iso_add _ _).sum (iso_add _ _)).symm

/-- Stable equivalence as a setoid. -/
instance relSetoid (X : Type*) [TopologicalSpace X] (A : Set X) : Setoid (RelObj X A) where
  r := Rel
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

end RelObj

/-- The commutative monoid of stable equivalence classes of difference elements. -/
def RelMonoid (X : Type*) [TopologicalSpace X] (A : Set X) : Type _ :=
  Quotient (RelObj.relSetoid X A)

namespace RelMonoid

/-- The class of a difference element with standard index types. -/
def mk (L : RelObj X A) : RelMonoid X A := Quotient.mk _ L

theorem mk_eq_mk {L L' : RelObj X A} (h : RelObj.Rel L L') : mk L = mk L' := Quotient.sound h

theorem mk_eq_mk_iff {L L' : RelObj X A} : mk L = mk L' ↔ RelObj.Rel L L' := Quotient.eq

theorem mk_eq_mk_of_iso {L L' : RelObj X A} (h : L.2.Iso L'.2) : mk L = mk L' :=
  mk_eq_mk (RelObj.Rel.of_iso h)

@[elab_as_elim]
theorem ind {C : RelMonoid X A → Prop} (h : ∀ L, C (mk L)) (a : RelMonoid X A) : C a :=
  Quotient.ind h a

instance : Zero (RelMonoid X A) := ⟨mk 0⟩

instance : Add (RelMonoid X A) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ h₁ _ _ h₂ => RelObj.Rel.add h₁ h₂⟩

theorem mk_add (L L' : RelObj X A) : mk (L + L') = mk L + mk L' := rfl

theorem mk_zero : mk (0 : RelObj X A) = 0 := rfl

instance : AddCommMonoid (RelMonoid X A) where
  add_assoc a b c := by
    induction a using ind with | h L => induction b using ind with | h L' =>
    induction c using ind with | h L'' =>
    refine mk_eq_mk_of_iso ?_
    refine (RelObj.iso_add _ _).trans (((RelObj.iso_add _ _).sum (Triple.Iso.refl _)).trans ?_)
    refine (Triple.iso_sum_assoc _ _ _).trans ?_
    exact ((Triple.Iso.refl _).sum (RelObj.iso_add _ _).symm).trans (RelObj.iso_add _ _).symm
  zero_add a := by
    induction a using ind with | h L =>
    exact mk_eq_mk_of_iso ((RelObj.iso_add _ _).trans (Triple.iso_zero_sum _))
  add_zero a := by
    induction a using ind with | h L =>
    exact mk_eq_mk_of_iso ((RelObj.iso_add _ _).trans (Triple.iso_sum_zero _))
  add_comm a b := by
    induction a using ind with | h L => induction b using ind with | h L' =>
    exact mk_eq_mk_of_iso ((RelObj.iso_add _ _).trans
      ((Triple.iso_sum_comm _ _).trans (RelObj.iso_add _ _).symm))
  nsmul := nsmulRec

theorem mk_eq_zero_of_isTrivial {L : RelObj X A} (h : L.2.IsTrivial) : mk L = 0 :=
  mk_eq_mk ⟨0, L, Triple.isTrivial_zero, h,
    (Triple.iso_sum_zero _).trans (Triple.iso_zero_sum _).symm⟩

end RelMonoid

/-- The relative K-group `K(X, A)`: the Grothendieck group of stable equivalence classes of
difference elements (Atiyah, *K-Theory*, §2.6). -/
abbrev KRel (X : Type*) [TopologicalSpace X] (A : Set X) : Type _ :=
  GrothendieckAddGroup (RelMonoid X A)

namespace Triple

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- The class `[L] ∈ K(X, A)` of a difference element. -/
def cls (L : Triple X A ι κ) : KRel X A :=
  GrothendieckAddGroup.of (RelMonoid.mk
    (RelObj.mk (L.reindex (Fintype.equivFin ι) (Fintype.equivFin κ))))

theorem cls_eq_of_iso {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.Iso L') :
    L.cls = L'.cls :=
  congrArg _ (RelMonoid.mk_eq_mk_of_iso ((h.reindex_left _ _).reindex_right _ _))

theorem cls_mk {n m : ℕ} (L : Triple X A (Fin n) (Fin m)) :
    L.cls = GrothendieckAddGroup.of (RelMonoid.mk (RelObj.mk L)) :=
  congrArg _ (RelMonoid.mk_eq_mk_of_iso ((Iso.refl L).reindex_left _ _))

theorem of_mk (L : RelObj X A) : GrothendieckAddGroup.of (RelMonoid.mk L) = L.2.cls := by
  obtain ⟨⟨n, m⟩, L⟩ := L
  exact (cls_mk L).symm

theorem cls_sum (L : Triple X A ι κ) (L' : Triple X A ι' κ') :
    (L.sum L').cls = L.cls + L'.cls := by
  rw [cls, cls, cls, ← map_add, ← RelMonoid.mk_add]
  refine congrArg GrothendieckAddGroup.of (RelMonoid.mk_eq_mk_of_iso ?_)
  refine ((L.sum L').iso_reindex _ _).symm.trans ?_
  exact ((L.iso_reindex _ _).sum (L'.iso_reindex _ _)).trans (RelObj.iso_add _ _).symm

theorem cls_eq_zero_of_isTrivial {L : Triple X A ι κ} (h : L.IsTrivial) : L.cls = 0 := by
  rw [cls, RelMonoid.mk_eq_zero_of_isTrivial (h.of_iso (L.iso_reindex _ _))]
  exact map_zero _

theorem cls_zero : (zero X A).cls = 0 := cls_eq_zero_of_isTrivial isTrivial_zero

end Triple

namespace KRel

theorem ind {C : KRel X A → Prop} (h : ∀ (n m : ℕ) (L : Triple X A (Fin n) (Fin m)), C L.cls)
    (hsub : ∀ x y, C x → C y → C (x - y)) (x : KRel X A) : C x := by
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of (M := RelMonoid X A) x
  induction a using RelMonoid.ind with | h L =>
  induction b using RelMonoid.ind with | h L' =>
  refine hsub _ _ ?_ ?_
  · rw [Triple.of_mk]; exact h _ _ L.2
  · rw [Triple.of_mk]; exact h _ _ L'.2

theorem addMonoidHom_ext {G : Type*} [AddCommGroup G] {f g : KRel X A →+ G}
    (h : ∀ (n m : ℕ) (L : Triple X A (Fin n) (Fin m)), f L.cls = g L.cls) : f = g :=
  GrothendieckAddGroup.addHom_ext fun a => by
    induction a using RelMonoid.ind with | h L =>
    rw [Triple.of_mk]; exact h _ _ L.2

end KRel

namespace Triple

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- The first family of a difference element, with index type `Fin`. -/
def pProj (L : Triple X A ι κ) : Proj X (Fintype.card ι) :=
  Proj.ofReindex (Fintype.equivFin ι) L.p L.continuous_p L.p_mul_self L.p_conjTranspose

/-- The second family of a difference element, with index type `Fin`. -/
def qProj (L : Triple X A ι κ) : Proj X (Fintype.card κ) :=
  Proj.ofReindex (Fintype.equivFin κ) L.q L.continuous_q L.q_mul_self L.q_conjTranspose

theorem mvnEquiv_pProj (L : Triple X A ι κ) : MvNEquiv L.p L.pProj :=
  Proj.mvnEquiv_ofReindex _ _ _ _ _

theorem mvnEquiv_qProj (L : Triple X A ι κ) : MvNEquiv L.q L.qProj :=
  Proj.mvnEquiv_ofReindex _ _ _ _ _

/-- The image `[p] - [q] ∈ K(X)` of a difference element. -/
def toK (L : Triple X A ι κ) : K X := L.pProj.toK - L.qProj.toK

theorem toK_eq {n m : ℕ} (L : Triple X A ι κ) (P : Proj X n) (Q : Proj X m)
    (hP : MvNEquiv L.p P) (hQ : MvNEquiv L.q Q) : L.toK = P.toK - Q.toK := by
  rw [toK, Proj.toK_eq_of_mvnEquiv (L.mvnEquiv_pProj.symm.trans hP),
    Proj.toK_eq_of_mvnEquiv (L.mvnEquiv_qProj.symm.trans hQ)]

theorem Iso.mvnEquiv_p {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.Iso L') :
    MvNEquiv L.p L'.p := by
  obtain ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, -⟩ := h
  exact ⟨L.p_mul_self, L'.p_mul_self, s, hs, hs1, hs2⟩

theorem Iso.mvnEquiv_q {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.Iso L') :
    MvNEquiv L.q L'.q := by
  obtain ⟨s, t, hs, ht, hs1, hs2, ht1, ht2, -⟩ := h
  exact ⟨L.q_mul_self, L'.q_mul_self, t, ht, ht1, ht2⟩

theorem Iso.toK_eq {L : Triple X A ι κ} {L' : Triple X A ι' κ'} (h : L.Iso L') :
    L.toK = L'.toK :=
  L.toK_eq L'.pProj L'.qProj (h.mvnEquiv_p.trans L'.mvnEquiv_pProj)
    (h.mvnEquiv_q.trans L'.mvnEquiv_qProj)

theorem toK_sum (L : Triple X A ι κ) (L' : Triple X A ι' κ') :
    (L.sum L').toK = L.toK + L'.toK := by
  rw [toK_eq (L.sum L') (L.pProj.blockSum L'.pProj) (L.qProj.blockSum L'.qProj)
    ((L.mvnEquiv_pProj.fromBlocks L'.mvnEquiv_pProj).trans (Proj.mvnEquiv_fromBlocks _ _))
    ((L.mvnEquiv_qProj.fromBlocks L'.mvnEquiv_qProj).trans (Proj.mvnEquiv_fromBlocks _ _)),
    Proj.toK_blockSum, Proj.toK_blockSum, toK, toK]
  ring

theorem IsTrivial.toK_eq_zero {L : Triple X A ι κ} (h : L.IsTrivial) : L.toK = 0 := by
  obtain ⟨w, hw, hw1, hw2, -⟩ := h
  have : MvNEquiv L.p L.q := ⟨L.p_mul_self, L.q_mul_self, w, hw, hw1, hw2⟩
  rw [toK, Proj.toK_eq_of_mvnEquiv (L.mvnEquiv_pProj.symm.trans (this.trans L.mvnEquiv_qProj)),
    sub_self]

theorem toK_pull (L : Triple X A ι κ) (f : C(Y, X)) (hf : ∀ y ∈ B, f y ∈ A) :
    (L.pull f hf).toK = TopComb.KTheory.pull f L.toK := by
  rw [toK, toK, map_sub, pull_toK, pull_toK]
  rfl

end Triple

namespace RelMonoid

/-- The homomorphism `[p, q, v] ↦ [p] - [q]` on classes of difference elements. -/
def toK : RelMonoid X A →+ K X where
  toFun := Quotient.lift (fun L => L.2.toK) fun L L' h => by
    obtain ⟨E, E', hE, hE', h⟩ := h
    have := h.toK_eq
    rw [Triple.toK_sum, Triple.toK_sum, hE.toK_eq_zero, hE'.toK_eq_zero] at this
    simpa using this
  map_zero' := Triple.isTrivial_zero.toK_eq_zero
  map_add' a b := by
    induction a using ind with | h L => induction b using ind with | h L' =>
    exact (RelObj.iso_add L L').toK_eq.trans (Triple.toK_sum _ _)

/-- Pullback of classes of difference elements along a map of pairs. -/
def pull (f : C(Y, X)) (hf : ∀ y ∈ B, f y ∈ A) : RelMonoid X A →+ RelMonoid Y B where
  toFun := Quotient.map (fun L => RelObj.mk (L.2.pull f hf)) fun L L' h => by
    obtain ⟨E, E', hE, hE', h⟩ := h
    exact ⟨RelObj.mk (E.2.pull f hf), RelObj.mk (E'.2.pull f hf), hE.pull f hf, hE'.pull f hf,
      h.pull f hf⟩
  map_zero' := rfl
  map_add' a b := by
    induction a using ind with | h L => induction b using ind with | h L' =>
    rfl

end RelMonoid

namespace KRel

/-- The homomorphism `K(X, A) → K(X)`, `[p, q, v] ↦ [p] - [q]`. -/
def toK : KRel X A →+ K X := GrothendieckAddGroup.lift RelMonoid.toK

theorem toK_cls {ι κ : Type*} [Fintype ι] [Fintype κ] (L : Triple X A ι κ) :
    toK L.cls = L.toK := by
  rw [Triple.cls, toK, GrothendieckAddGroup.lift_apply_of]
  exact (L.iso_reindex _ _).toK_eq.symm

/-- The inclusion of a subspace. -/
abbrev incl (A : Set X) : C(A, X) := (ContinuousMap.id X).restrict A

theorem pull_incl_toK (x : KRel X A) : TopComb.KTheory.pull (incl A) (toK x) = 0 := by
  induction x using KRel.ind with
  | h n m L =>
    rw [toK_cls, Triple.toK, map_sub, pull_toK, pull_toK, sub_eq_zero]
    refine Proj.toK_eq_of_mvnEquiv ?_
    have h2 : MvNEquiv (fun a : A => L.p a) (fun a : A => L.q a) :=
      ⟨fun a => L.p_mul_self a, fun a => L.q_mul_self a, L.v, L.continuous_v, L.v_left,
        L.v_right⟩
    exact (L.mvnEquiv_pProj.comp (incl A)).symm.trans (h2.trans (L.mvnEquiv_qProj.comp (incl A)))
  | hsub x y hx hy => rw [map_sub, map_sub, hx, hy, sub_zero]

theorem exists_toK_eq {x : K X} (hx : TopComb.KTheory.pull (incl A) x = 0) :
    ∃ y : KRel X A, toK y = x := by
  obtain ⟨N, P, n, rfl⟩ := K.exists_eq_toK_sub_natCast x
  rw [map_sub, pull_toK, map_natCast, sub_eq_zero, ← Proj.toK_one, Proj.toK_eq_toK_iff] at hx
  obtain ⟨m, -, -, w, hw, hw1, hw2⟩ := hx
  let L : Triple X A (Fin (N + m)) (Fin (n + m)) :=
    { p := P.blockSum (Proj.one X m)
      q := (Proj.one X n).blockSum (Proj.one X m)
      v := w
      continuous_p := (P.blockSum (Proj.one X m)).continuous
      continuous_q := ((Proj.one X n).blockSum (Proj.one X m)).continuous
      continuous_v := hw
      p_mul_self := (P.blockSum (Proj.one X m)).mul_self
      p_conjTranspose := (P.blockSum (Proj.one X m)).conjTranspose_eq
      q_mul_self := ((Proj.one X n).blockSum (Proj.one X m)).mul_self
      q_conjTranspose := ((Proj.one X n).blockSum (Proj.one X m)).conjTranspose_eq
      v_left := hw1
      v_right := hw2 }
  refine ⟨L.cls, ?_⟩
  rw [toK_cls, Triple.toK_eq L _ _ (Proj.mvnEquiv_refl (P.blockSum (Proj.one X m)))
    (Proj.mvnEquiv_refl ((Proj.one X n).blockSum (Proj.one X m))), Proj.toK_blockSum,
    Proj.toK_blockSum, Proj.toK_one, Proj.toK_one]
  ring

/-- Half-exactness of `K(X, A) → K(X) → K(A)`: the range of `K(X, A) → K(X)` is the kernel of
the restriction to `A` (Atiyah, *K-Theory*, Proposition 2.4.4). -/
theorem range_toK :
    (toK : KRel X A →+ K X).range = (TopComb.KTheory.pull (incl A)).toAddMonoidHom.ker := by
  ext x
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    exact pull_incl_toK y
  · exact exists_toK_eq

/-- Pullback of relative classes along a map of pairs `(Y, B) → (X, A)`. -/
def pull (f : C(Y, X)) (hf : ∀ y ∈ B, f y ∈ A) : KRel X A →+ KRel Y B :=
  GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp (RelMonoid.pull f hf))

theorem pull_cls {ι κ : Type*} [Fintype ι] [Fintype κ] (L : Triple X A ι κ) (f : C(Y, X))
    (hf : ∀ y ∈ B, f y ∈ A) : pull f hf L.cls = (L.pull f hf).cls := by
  rw [Triple.cls, pull, GrothendieckAddGroup.lift_apply_of]
  rfl

theorem toK_pull (f : C(Y, X)) (hf : ∀ y ∈ B, f y ∈ A) (x : KRel X A) :
    toK (pull f hf x) = TopComb.KTheory.pull f (toK x) := by
  induction x using KRel.ind with
  | h n m L => rw [pull_cls, toK_cls, toK_cls, Triple.toK_pull]
  | hsub x y hx hy => rw [map_sub, map_sub, map_sub, hx, hy, map_sub]

theorem pull_id :
    pull (A := A) (B := A) (ContinuousMap.id X) (fun _ h => h) = AddMonoidHom.id (KRel X A) :=
  addMonoidHom_ext fun _ _ L => (pull_cls L _ _).trans rfl

theorem pull_comp {Z : Type*} [TopologicalSpace Z] {C : Set Z} (g : C(Y, X))
    (hg : ∀ y ∈ B, g y ∈ A) (f : C(Z, Y)) (hf : ∀ z ∈ C, f z ∈ B) :
    pull (g.comp f) (fun z hz => hg _ (hf z hz)) = (pull f hf).comp (pull g hg) :=
  addMonoidHom_ext fun _ _ L => by
    rw [AddMonoidHom.comp_apply, pull_cls, pull_cls, pull_cls]
    rfl

end KRel

namespace RelObj

variable {k l : ℕ}

/-- The tensor product `R ⊗ L` of a family of projections with a difference element. -/
def smul (R : Proj X k) (L : RelObj X A) : RelObj X A :=
  mk (((Triple.ofProj R).prod L.2).reindex finProdFinEquiv finProdFinEquiv)

theorem iso_smul (R : Proj X k) (L : RelObj X A) :
    (smul R L).2.Iso ((Triple.ofProj R).prod L.2) :=
  (Triple.iso_reindex _ _ _).symm

theorem isTrivial_smul (R : Proj X k) {L : RelObj X A} (h : L.2.IsTrivial) :
    (smul R L).2.IsTrivial :=
  ((Triple.isTrivial_ofProj R).prod h).of_iso (iso_smul R L).symm

theorem Rel.smul (R : Proj X k) {L L' : RelObj X A} (h : Rel L L') :
    Rel (smul R L) (smul R L') := by
  obtain ⟨E, E', hE, hE', h⟩ := h
  refine ⟨RelObj.smul R E, RelObj.smul R E', isTrivial_smul R hE, isTrivial_smul R hE', ?_⟩
  refine ((iso_smul R L).sum (iso_smul R E)).trans ?_
  refine (Triple.iso_prod_sum' _ _ _).symm.trans ?_
  refine ((Triple.Iso.refl _).prod h).trans ?_
  refine (Triple.iso_prod_sum' _ _ _).trans ?_
  exact ((iso_smul R L').sum (iso_smul R E')).symm

theorem iso_smul_add (R : Proj X k) (L L' : RelObj X A) :
    (smul R (L + L')).2.Iso (smul R L + smul R L').2 :=
  (iso_smul R _).trans <| ((Triple.Iso.refl _).prod (iso_add L L')).trans <|
    (Triple.iso_prod_sum' _ _ _).trans <|
      ((iso_smul R L).symm.sum (iso_smul R L').symm).trans (iso_add _ _).symm

theorem iso_smul_zero (R : Proj X k) : (smul R (0 : RelObj X A)).2.Iso (0 : RelObj X A).2 :=
  (iso_smul R _).trans
    (Triple.iso_of_isEmpty ((Triple.ofProj R).prod (Triple.zero X A)) (Triple.zero X A))

end RelObj

namespace RelMonoid

/-- Tensor product with a family of projections on classes of difference elements. -/
def smul {k : ℕ} (R : Proj X k) : RelMonoid X A →+ RelMonoid X A where
  toFun := Quotient.map (RelObj.smul R) fun _ _ h => RelObj.Rel.smul R h
  map_zero' := mk_eq_mk_of_iso (RelObj.iso_smul_zero R)
  map_add' a b := by
    induction a using ind with | h L => induction b using ind with | h L' =>
    exact mk_eq_mk_of_iso (RelObj.iso_smul_add R L L')

end RelMonoid

namespace KRel

variable {k l : ℕ}

/-- Tensor product with a family of projections on `K(X, A)`. -/
def smulHom (R : Proj X k) : KRel X A →+ KRel X A :=
  GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp (RelMonoid.smul R))

theorem smulHom_cls {ι κ : Type*} [Fintype ι] [Fintype κ] (R : Proj X k) (L : Triple X A ι κ) :
    smulHom R L.cls = ((Triple.ofProj R).prod L).cls := by
  rw [Triple.cls, smulHom, GrothendieckAddGroup.lift_apply_of]
  show GrothendieckAddGroup.of (RelMonoid.mk (RelObj.smul R _)) = _
  rw [Triple.of_mk]
  exact Triple.cls_eq_of_iso ((RelObj.iso_smul R _).trans
    ((Triple.Iso.refl _).prod (L.iso_reindex _ _).symm))

theorem smulHom_eq_of_mvnEquiv {R : Proj X k} {R' : Proj X l} (h : MvNEquiv R R') :
    smulHom (A := A) R = smulHom R' :=
  addMonoidHom_ext fun _ _ L => by
    rw [smulHom_cls, smulHom_cls]
    exact Triple.cls_eq_of_iso ((Triple.iso_ofProj h).prod (Triple.Iso.refl _))

theorem smulHom_one : smulHom (A := A) (Proj.one X 1) = AddMonoidHom.id _ :=
  addMonoidHom_ext fun _ _ L => by
    rw [smulHom_cls]
    exact Triple.cls_eq_of_iso (Triple.iso_ofProj_one_prod L)

theorem smulHom_zero : smulHom (A := A) (Proj.zero X 0) = 0 :=
  addMonoidHom_ext fun _ _ L => by
    rw [smulHom_cls, AddMonoidHom.zero_apply, ← Triple.cls_zero]
    exact Triple.cls_eq_of_iso (Triple.iso_of_isEmpty _ _)

theorem smulHom_blockSum (R : Proj X k) (R' : Proj X l) :
    smulHom (A := A) (R.blockSum R') = smulHom R + smulHom R' :=
  addMonoidHom_ext fun _ _ L => by
    rw [AddMonoidHom.add_apply, smulHom_cls, smulHom_cls, smulHom_cls, ← Triple.cls_sum]
    refine Triple.cls_eq_of_iso ?_
    refine ((Triple.Iso.of_eq (Triple.ofProj_blockSum R R')).prod (Triple.Iso.refl _)).trans ?_
    exact ((Triple.iso_reindex _ _ _).symm.prod (Triple.Iso.refl _)).trans
      (Triple.iso_prod_sum _ _ _)

theorem smulHom_kron (R : Proj X k) (R' : Proj X l) :
    smulHom (A := A) (R.kron R') = (smulHom R).comp (smulHom R') :=
  addMonoidHom_ext fun _ _ L => by
    rw [AddMonoidHom.comp_apply, smulHom_cls, smulHom_cls, smulHom_cls]
    refine Triple.cls_eq_of_iso ?_
    refine ((Triple.Iso.of_eq (Triple.ofProj_kron R R')).prod (Triple.Iso.refl _)).trans ?_
    exact ((Triple.iso_reindex _ _ _).symm.prod (Triple.Iso.refl _)).trans
      (Triple.iso_prod_assoc _ _ _)

/-- The action of `Vect X` on `K(X, A)` by tensor products. -/
def vectAction : Vect X →+* AddMonoid.End (KRel X A) where
  toFun := Quotient.lift (fun R => smulHom R.2) fun _ _ h => smulHom_eq_of_mvnEquiv h
  map_one' := smulHom_one
  map_zero' := smulHom_zero
  map_add' a b := by
    induction a using Vect.ind with | h N R => induction b using Vect.ind with | h M R' =>
    rw [← Proj.toVect_blockSum]
    exact smulHom_blockSum R R'
  map_mul' a b := by
    induction a using Vect.ind with | h N R => induction b using Vect.ind with | h M R' =>
    rw [← Proj.toVect_kron]
    exact smulHom_kron R R'

/-- The action of `K X` on `K(X, A)`. -/
def action : K X →+* AddMonoid.End (KRel X A) := K.liftRingHom vectAction

/-- `K(X, A)` is a `K(X)`-module: a bundle acts on difference elements by tensor product. -/
instance instModule : Module (K X) (KRel X A) := Module.compHom (KRel X A) (action (A := A))

theorem smul_def (a : K X) (x : KRel X A) : a • x = action a x := rfl

theorem toK_smul_cls (R : Proj X k) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : Triple X A ι κ) : R.toK • L.cls = ((Triple.ofProj R).prod L).cls := by
  rw [smul_def, action, Proj.toK, K.liftRingHom_toK]
  exact smulHom_cls R L

theorem toK_prod_ofProj (R : Proj X k) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : Triple X A ι κ) : ((Triple.ofProj R).prod L).toK = R.toK * L.toK := by
  rw [Triple.toK_eq _ (R.kron L.pProj) (R.kron L.qProj)
    ((R.mvnEquiv_refl.kronecker L.mvnEquiv_pProj).trans (Proj.mvnEquiv_kronecker _ _))
    ((R.mvnEquiv_refl.kronecker L.mvnEquiv_qProj).trans (Proj.mvnEquiv_kronecker _ _)),
    Proj.toK_kron, Proj.toK_kron, Triple.toK, mul_sub]

/-- `K(X, A) → K(X)` is `K(X)`-linear. -/
theorem toK_smul (a : K X) (x : KRel X A) : toK (a • x) = a * toK x := by
  have key : ∀ {k : ℕ} (R : Proj X k) (y : KRel X A), toK (R.toK • y) = R.toK * toK y := by
    intro k R y
    induction y using KRel.ind with
    | h n m L => rw [toK_smul_cls, toK_cls, toK_cls, toK_prod_ofProj]
    | hsub y z hy hz => rw [smul_sub, map_sub, map_sub, hy, hz, mul_sub]
  let f : K X →+ K X := (toK : KRel X A →+ K X).comp ((AddMonoidHom.flip
    (smulAddHom (K X) (KRel X A))) x)
  let g : K X →+ K X := (AddMonoidHom.mulRight (toK x))
  have : f = g := K.addMonoidHom_ext fun R => key R x
  exact DFunLike.congr_fun this a

end KRel

end TopComb.KTheory
