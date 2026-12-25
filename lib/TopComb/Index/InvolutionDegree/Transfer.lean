module

public import TopComb.Index.InvolutionDegree.Homology

/-!
# The transfer of an invariant class to the fixed set of an involution

Let `t` be an involution of a space `X`. An invariant cycle modulo two of degree `n` determines
cycles of degrees `0, …, n` in the fixed set: the fixed chains of its tower. If the complex `s C(X)`
has no homology in degree `n + 1`, then the classes of these cycles depend only on the homology
class, and every invariant class arises in this way. `IsTransfer` is the resulting relation between
an invariant class `μ` of `X` and classes of the fixed set. It is additive, and natural for
equivariant maps.
-/

@[expose] public section

open CategoryTheory Limits Set TauCeti

namespace TopComb.InvolutionDegree

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {t : C(X, X)}
  (ht : ∀ x, t (t x) = x) {t' : C(Y, Y)} (ht' : ∀ y, t' (t' y) = y)

/-- The classes `w j` of the fixed set are the classes of the fixed chains of a tower over a cycle
that represents `μ`. -/
def IsTransfer {n : ℕ} (μ : H X n) (w : ∀ j, H (Fix t) j) : Prop :=
  ∃ ζ z, IsCls ζ μ ∧ (smith t ht).Tower n ζ z ∧
    ∀ j ≤ n, ∃ x : Chain (Fix t) j, push (incl (Fix t)) j x = z j ∧ IsCls x (w j)

variable {n : ℕ} {μ ν : H X n} {w w' : ∀ j, H (Fix t) j}

variable {ht} in
/-- The fixed chains of a tower over a cycle have classes in the fixed set. -/
theorem exists_isCls_tower {ζ : Chain X n} {z : ∀ j, Chain X j} (hz : (smith t ht).Tower n ζ z)
    (hζ : (smith t ht).IsCycle n ζ) : ∃ w : ∀ j, H (Fix t) j, ∀ j ≤ n,
      ∃ x : Chain (Fix t) j, push (incl (Fix t)) j x = z j ∧ IsCls x (w j) := by
  have h3 : ∀ j, ∃ w : H (Fix t) j, j ≤ n →
      ∃ x : Chain (Fix t) j, push (incl (Fix t)) j x = z j ∧ IsCls x w := by
    intro j
    by_cases hj : j ≤ n
    · obtain ⟨x, hx⟩ := mem_supp_iff_exists.1 (hz.mem j hj)
      have h4 := (smith_isCycle_iff ht).1 (hz.isCycle hζ j hj)
      rw [← hx] at h4
      obtain ⟨w, hw⟩ := (isCyc_of_push_incl h4).exists_isCls
      exact ⟨w, fun _ => ⟨x, hx, hw⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose w hw using h3
  exact ⟨w, hw⟩

/-- If `s C(X)` has no homology in degree `n + 1`, every invariant class of degree `n` has a
transfer. -/
theorem exists_isTransfer (hV : (smith t ht).Vanishes (n + 1)) (hμ : hmap t n μ = μ) :
    ∃ w, IsTransfer ht μ w := by
  obtain ⟨ζ, hζ⟩ := exists_isCls μ
  have h1 : IsCls (sig t n ζ) 0 := by
    have h2 := hζ.add (hζ.map t)
    rwa [hμ, SmithComplex.add_self] at h2
  obtain ⟨e, he⟩ := h1.eq_zero_iff.1 rfl
  obtain ⟨b, hb, hsb⟩ := hV.exists_invariant ((smith_isCycle_iff ht).2 hζ.isCyc) he
  obtain ⟨z, hz⟩ := (smith t ht).exists_tower hb hsb
  obtain ⟨w, hw⟩ := exists_isCls_tower hz hb
  refine ⟨w, _, z, ?_, hz, hw⟩
  have h5 := hζ.add (isCls_bd b)
  rwa [add_zero] at h5

variable {ht ht'}

theorem IsTransfer.add (h : IsTransfer ht μ w) (h' : IsTransfer ht ν w') :
    IsTransfer ht (μ + ν) fun j => w j + w' j := by
  obtain ⟨ζ, z, h1, h2, h3⟩ := h
  obtain ⟨ζ', z', h1', h2', h3'⟩ := h'
  refine ⟨_, _, h1.add h1', h2.add h2', fun j hj => ?_⟩
  obtain ⟨x, hx, hw⟩ := h3 j hj
  obtain ⟨x', hx', hw'⟩ := h3' j hj
  exact ⟨x + x', by rw [map_add, hx, hx'], hw.add hw'⟩

theorem apply_mem_fix {f : C(X, Y)} (hf : ∀ x, f (t x) = t' (f x)) {x : X} (hx : x ∈ Fix t) :
    f x ∈ Fix t' := by
  change t' (f x) = f x
  rw [← hf, show t x = x from hx]

/-- The map of fixed sets of an equivariant map. -/
def fixMap (f : C(X, Y)) (hf : ∀ x, f (t x) = t' (f x)) : C(Fix t, Fix t') :=
  ⟨fun x => ⟨f x, apply_mem_fix hf x.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem incl_comp_fixMap (f : C(X, Y)) (hf : ∀ x, f (t x) = t' (f x)) :
    (incl (Fix t')).comp (fixMap f hf) = f.comp (incl (Fix t)) := rfl

/-- **Naturality of the transfer** for equivariant maps. -/
theorem IsTransfer.map (h : IsTransfer ht μ w) (f : C(X, Y)) (hf : ∀ x, f (t x) = t' (f x)) :
    IsTransfer ht' (hmap f n μ) fun j => hmap (fixMap f hf) j (w j) := by
  obtain ⟨ζ, z, h1, h2, h3⟩ := h
  refine ⟨_, _, h1.map f, h2.map (L := smith t' ht') (push f) (fun n x => (bd_push f n x).symm)
    (fun n x => sig_push (t := t) (t' := t') (f := f) hf n x)
    (fun n x hx => push_mem_supp (fun y hy => apply_mem_fix hf hy) hx),
    fun j hj => ?_⟩
  obtain ⟨x, hx, hw⟩ := h3 j hj
  exact ⟨_, by rw [push_push, incl_comp_fixMap f hf, ← push_push, hx], hw.map _⟩

/-- The transfer of the zero class is zero. -/
theorem IsTransfer.eq_zero (hV : (smith t ht).Vanishes (n + 1)) (h : IsTransfer ht (0 : H X n) w)
    {j : ℕ} (hj : j ≤ n) : w j = 0 := by
  obtain ⟨ζ, z, h1, h2, h3⟩ := h
  obtain ⟨e, he⟩ := h1.eq_zero_iff.1 rfl
  obtain ⟨y, hy, hzy⟩ := h2.exists_eq_d hV he j hj
  obtain ⟨x, hx, hw⟩ := h3 j hj
  obtain ⟨y', rfl⟩ := mem_supp_iff_exists.1 hy
  refine hw.eq_zero_iff.2 ⟨y', push_incl_injective _ _ ?_⟩
  rw [hx, hzy, ← bd_push]
  rfl

/-- **Uniqueness of the transfer.** -/
theorem IsTransfer.unique (hV : (smith t ht).Vanishes (n + 1)) (h : IsTransfer ht μ w)
    (h' : IsTransfer ht μ w') {j : ℕ} (hj : j ≤ n) : w j = w' j := by
  have h1 := h.add h'
  rw [SmithComplex.add_self] at h1
  exact SmithComplex.eq_of_add_eq_zero (h1.eq_zero hV hj)

end

end TopComb.InvolutionDegree
