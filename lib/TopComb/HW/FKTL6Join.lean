module

public import TopComb.HW.FKTW12
public import TopComb.PLMfd.Join
public import TopComb.PLMfd.Sphere
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.Glue

@[expose] public section

/-!
# Internal joins as PL joins (input of Weber's Lemma 6)

Weber's Lemma 6 works in `∂N = f(∂γ_λ) * S`, an **internal** join in `ℝ^m`
(`TopComb.HW.joinSet`, the union of the segments). The PL theory of joins in lib
(`PLMfd/Join.lean`) is for the **external** join `TopComb.joinSet S T ⊆ E × F × ℝ`. This file
identifies the two when the join coordinates are unique.

* `joinSum`: the linear map `(u, v, t) ↦ u + v`; `joinSet_eq_image`: for nonempty `A`, `B`, the
  internal join is the image of the external one under `joinSum`.
* `IsJoinInj A B`: `joinSum` is injective on the external join (unique join coordinates).
* `joinIntEquiv`: then the external join is PL homeomorphic to the internal one, by `joinSum`.
* `IsPLSphere.joinInt_ball`, `IsPLBallE.joinInt`: the internal join of a PL `p`-sphere (or ball)
  and a PL `q`-ball with unique join coordinates is a PL `(p + q + 1)`-ball.
-/

noncomputable section

open Set

namespace TopComb.HW

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sum map `(u, v, t) ↦ u + v`, carrying the external join onto the internal one. -/
def joinSum : V × V × ℝ →L[ℝ] V :=
  ContinuousLinearMap.fst ℝ V (V × ℝ) +
    (ContinuousLinearMap.fst ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ V (V × ℝ))

theorem joinSum_apply (z : V × V × ℝ) : joinSum z = z.1 + z.2.1 := rfl

theorem joinSum_joinPt (x y : V) (t : ℝ) :
    joinSum (TopComb.joinPt x y t) = (1 - t) • x + t • y := rfl

/-- **The internal join is the image of the external join** under `(u, v, t) ↦ u + v`. -/
theorem joinSet_eq_image {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    joinSet A B = joinSum '' TopComb.joinSet A B := by
  ext w
  constructor
  · rintro ((hw | hw) | hw)
    · obtain ⟨y, hy⟩ := hB
      exact ⟨TopComb.joinPt w y 0, ⟨w, hw, y, hy, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by
        rw [joinSum_joinPt]; simp⟩
    · obtain ⟨x, hx⟩ := hA
      exact ⟨TopComb.joinPt x w 1, ⟨x, hx, w, hw, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by
        rw [joinSum_joinPt]; simp⟩
    · obtain ⟨x, hx, hw⟩ := mem_iUnion₂.1 hw
      obtain ⟨z, hz, a, b, ha, hb, hab, rfl⟩ := mem_iUnion₂.1 hw
      refine ⟨TopComb.joinPt x z b, ⟨x, hx, z, hz, b, ⟨hb, by linarith⟩, rfl⟩, ?_⟩
      rw [joinSum_joinPt, show 1 - b = a by linarith]
  · intro hw
    obtain ⟨z, ⟨x, hx, y, hy, t, ht, hz⟩, hzw⟩ := hw
    rw [← hzw, hz, joinSum_joinPt]
    exact Or.inr (mem_iUnion₂.2 ⟨x, hx, mem_iUnion₂.2
      ⟨y, hy, 1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩⟩)

/-- **Unique join coordinates**: `(u, v, t) ↦ u + v` is injective on the external join. -/
def IsJoinInj (A B : Set V) : Prop :=
  InjOn (joinSum : V × V × ℝ → V) (TopComb.joinSet A B)

variable [FiniteDimensional ℝ V]

/-- **The external join is PL homeomorphic to the internal join** when the join coordinates are
unique and the external join is a compact polyhedron. -/
def joinIntEquiv {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty)
    (hP : IsCompactPolyhedron (TopComb.joinSet A B)) (hinj : IsJoinInj A B) :
    PLEquiv (TopComb.joinSet A B) (joinSet A B) :=
  PLEquiv.ofInjOn' hP (TauCeti.isPLOn_continuousAffineMap
    (joinSum : V × V × ℝ →L[ℝ] V).toContinuousAffineMap _) hinj (joinSet_eq_image hA hB).symm

theorem joinIntEquiv_apply {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty)
    (hP : IsCompactPolyhedron (TopComb.joinSet A B)) (hinj : IsJoinInj A B)
    (z : TopComb.joinSet A B) :
    ((joinIntEquiv hA hB hP hinj).toHomeomorph z : V) = joinSum (z : V × V × ℝ) :=
  PLEquiv.ofInjOn'_apply _ _ _ _ z

omit [FiniteDimensional ℝ V] in
theorem IsPLBallE.nonempty {n : ℕ} {X : Set V} (h : IsPLBallE n X) : X.Nonempty := by
  obtain ⟨e⟩ := h
  exact ⟨_, (e.toHomeomorph ⟨0, show (0 : Fin n → ℝ) ∈ unitCube n from ⟨le_rfl, zero_le_one⟩⟩).2⟩

/-- **The internal join of a PL `p`-sphere and a PL `q`-ball** with unique join coordinates is a
PL `(p + q + 1)`-ball. -/
theorem IsPLSphere.joinInt_ball {p q : ℕ} {S T : Set V} (hS : IsPLSphere p S)
    (hT : IsPLBallE q T) (hinj : IsJoinInj S T) : IsPLBallE (p + q + 1) (joinSet S T) := by
  have hB := hS.join_ball hT
  exact hB.of_plEquiv (joinIntEquiv (TopComb.IsPLSphere.nonempty hS) (IsPLBallE.nonempty hT)
    hB.isCompactPolyhedron' hinj)

/-- **The internal join of two PL balls** with unique join coordinates is a PL ball. -/
theorem IsPLBallE.joinInt {p q : ℕ} {S T : Set V} (hS : IsPLBallE p S) (hT : IsPLBallE q T)
    (hinj : IsJoinInj S T) : IsPLBallE (p + q + 1) (joinSet S T) := by
  have hB := hS.join hT
  exact hB.of_plEquiv (joinIntEquiv (IsPLBallE.nonempty hS) (IsPLBallE.nonempty hT)
    hB.isCompactPolyhedron' hinj)

end TopComb.HW
