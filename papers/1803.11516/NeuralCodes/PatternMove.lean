module

public import NeuralCodes.PatternMatch
public import NeuralCodes.Rule

/-!
# Permutations realizing affine transition rules

For a positive step size every point has a unique orbit and an integer position
along that orbit. Transport the orbit by a matching of profiles, preserving the
integer position. This carries an advance by the source step to an advance by the
destination step.
-/

@[expose] public section

namespace NeuralCodes.Counter

/-- A marked position in a world of bit patterns. -/
abbrev Point (Q : Type) := World Q × ℤ

variable {Q : Type} {m : ℕ}

/-- Translate the marked position without changing the patterns. -/
def translate (d : ℤ) (x : Point Q) : Point Q := (x.1, x.2 + d)

private def locate (hm : 0 < m) : (Orbit Q m × ℤ) ≃ Point Q where
  toFun p := (p.1.1, (m : ℤ) * p.2 + p.1.2.val)
  invFun p := ((p.1, ⟨(p.2 % m).toNat, by
    have := Int.emod_lt_of_pos p.2 (show 0 < (m : ℤ) by omega)
    omega⟩), p.2 / m)
  left_inv := by
    rintro ⟨⟨w, a⟩, z⟩
    have h₀ : 0 ≤ (a.val : ℤ) := by omega
    have h₁ : (a.val : ℤ) < m := by omega
    have h₂ : (m : ℤ) ≠ 0 := by omega
    refine Prod.ext (Prod.ext rfl (Fin.ext ?_)) ?_
    · dsimp only
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt h₀ h₁]
      simp
    · dsimp only
      rw [Int.mul_add_ediv_left _ _ h₂, Int.ediv_eq_zero_of_lt h₀ h₁, add_zero]
  right_inv := by
    rintro ⟨w, z⟩
    refine Prod.ext rfl ?_
    dsimp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by omega)), Int.mul_ediv_add_emod]

private theorem advance (hm : 0 < m) (u : Orbit Q m) (z : ℤ) :
    translate m (locate hm (u, z)) = locate hm (u, z + 1) := by
  refine Prod.ext rfl ?_
  change (m : ℤ) * z + u.2.val + m = (m : ℤ) * (z + 1) + u.2.val
  rw [Int.mul_add, Int.mul_one, add_right_comm]

/-- A rule respecting the marked world acts by a permutation fixing its origin,
intertwining the translations and identifying the corresponding bits. -/
theorem move (r : Rule Q) (w : World Q)
    (h : ∀ x : ℤ, w.2 r.src (r.m * x + r.r) = w.2 r.dst (r.n * x + r.s)) :
    ∃ e : Equiv.Perm (Point Q), e (w, 0) = (w, 0) ∧
      (∀ x, e (translate r.m x) = translate r.n (e x)) ∧
      ∀ x, x.1.2 r.src (x.2 + r.r) = (e x).1.2 r.dst ((e x).2 + r.s) := by
  let u : Orbit Q r.m := (w, ⟨0, r.hm⟩)
  let v : Orbit Q r.n := (w, ⟨0, r.hn⟩)
  have hp : profile r.src r.r u = profile r.dst r.s v := by
    funext z
    simpa [profile, u, v] using h z
  obtain ⟨f, hf, hmatch⟩ := match_orbits r.hm r.hn r.src r.dst r.r r.s u v hp
  let e := (locate r.hm).symm.trans ((f.prodCongr (Equiv.refl ℤ)).trans (locate r.hn))
  have he (a : Orbit Q r.m) (z : ℤ) :
      e (locate r.hm (a, z)) = locate r.hn (f a, z) := by
    simp [e]
  refine ⟨e, ?_, ?_, ?_⟩
  · have hz : locate r.hm (u, 0) = (w, 0) := by simp [locate, u]
    rw [← hz, he, hf]
    simp [locate, u, v]
  · intro x
    obtain ⟨⟨a, z⟩, rfl⟩ := (locate r.hm).surjective x
    rw [advance, he, he, advance]
  · intro x
    obtain ⟨⟨a, z⟩, rfl⟩ := (locate r.hm).surjective x
    rw [he]
    exact congrFun (hmatch a) z

end NeuralCodes.Counter
