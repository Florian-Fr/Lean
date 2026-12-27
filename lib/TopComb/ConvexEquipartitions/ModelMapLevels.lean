module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Clusters of finitely many real numbers at a given scale

Let `v a`, `a ∈ W`, be finitely many real numbers and `t ≥ 0`. Two of them belong to the same
cluster at the scale `t` if they are joined by a chain of the numbers with steps of length at most
`t`. The clusters are intervals of the family, so they are linearly ordered.

* `ScaleReach v t a b`: the cluster of `b` does not lie above the cluster of `a`. Equivalently, `b`
  is reached from `a` by steps that go down by any amount or up by at most `t`.
* `scaleLevel v t a`: the number of the elements that are reached from `a`; it orders the clusters
  (`scaleLevel_le_iff`).
* `ScaleReach.le_add`: the difference of two elements of one cluster is at most `|W| t`.
* `ScaleReach.mono`: the clusters at a larger scale are unions of clusters at a smaller scale.
* `eventually_scaleLevel_eq`: if no difference `v b - v a` equals `t`, the levels do not change under
  a small change of `v` and `t`.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Set Filter Topology

namespace TopComb.ConvexEquipartitions

variable {W : Type*}

/-- For a total preorder `S` on a finite set, the number of the elements that do not come after `a`
determines the order. -/
theorem ncard_le_ncard_iff_of_total [Finite W] {S : W → W → Prop} (htot : ∀ a b, S a b ∨ S b a)
    (htrans : ∀ a b c, S a b → S b c → S a c) (a b : W) :
    {c | S c a}.ncard ≤ {c | S c b}.ncard ↔ S a b := by
  constructor
  · intro h
    by_contra h1
    have h2 := (htot a b).resolve_left h1
    refine h.not_gt (Set.ncard_lt_ncard ⟨fun c hc => htrans c b a hc h2, fun h3 => ?_⟩
      (Set.toFinite _))
    exact h1 (h3 ((htot a a).elim id id))
  · exact fun h => Set.ncard_le_ncard (fun c hc => htrans c a b hc h) (Set.toFinite _)

/-- `b` is reached from `a` by steps that go down by any amount or up by at most `t`. -/
def ScaleReach (v : W → ℝ) (t : ℝ) (a b : W) : Prop :=
  Relation.ReflTransGen (fun e f => v f ≤ v e + t) a b

/-- The number of the elements that are reached from `a` at the scale `t`. -/
noncomputable def scaleLevel (v : W → ℝ) (t : ℝ) (a : W) : ℝ := ({c | ScaleReach v t a c}.ncard : ℝ)

variable {v : W → ℝ} {t : ℝ}

theorem ScaleReach.total (ht : 0 ≤ t) (a b : W) : ScaleReach v t a b ∨ ScaleReach v t b a := by
  rcases le_total (v a) (v b) with h | h
  · exact Or.inr (.single (h.trans (by linarith)))
  · exact Or.inl (.single (h.trans (by linarith)))

/-- The clusters at a larger scale are unions of clusters at a smaller scale. -/
theorem ScaleReach.mono {t' : ℝ} (h : t ≤ t') {a b : W} (hab : ScaleReach v t a b) :
    ScaleReach v t' a b := by
  induction hab with
  | refl => exact .refl
  | tail _ h1 ih => exact ih.tail (h1.trans (by linarith))

/-- The order of the levels is the order of the clusters. -/
theorem scaleLevel_le_iff [Finite W] (ht : 0 ≤ t) (a b : W) :
    scaleLevel v t a ≤ scaleLevel v t b ↔ ScaleReach v t b a := by
  rw [scaleLevel, scaleLevel, Nat.cast_le]
  exact ncard_le_ncard_iff_of_total (S := fun c a => ScaleReach v t a c)
    (fun a b => ScaleReach.total ht b a) (fun a b c h h' => h'.trans h) a b

theorem scaleLevel_lt_iff [Finite W] (ht : 0 ≤ t) (a b : W) :
    scaleLevel v t a < scaleLevel v t b ↔ ¬ScaleReach v t a b := by
  rw [← not_le, scaleLevel_le_iff ht]

/-- An element that is reached from `a` lies at most `|W| t` above `a`. -/
theorem ScaleReach.le_add [Finite W] (ht : 0 ≤ t) {a b : W} (h : ScaleReach v t a b) :
    v b ≤ v a + Nat.card W * t := by
  by_contra! hb
  have key : ∀ m : ℕ, m ≤ Nat.card W → m + 1 ≤ {c | v c ≤ v a + m * t}.ncard := by
    intro m
    induction m with
    | zero =>
      intro _
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨a, by simp⟩
    | succ m ih =>
      intro hm
      refine (Nat.succ_le_succ (ih (by omega))).trans
        (Set.ncard_lt_ncard ⟨fun c (hc : _ ≤ _) => ?_, fun h1 => ?_⟩ (Set.toFinite _))
      · change _ ≤ _
        push_cast
        linarith
      · have h2 : ∀ c, ScaleReach v t a c → v c ≤ v a + m * t := by
          intro c hc
          induction hc with
          | refl => nlinarith [Nat.cast_nonneg (α := ℝ) m]
          | tail _ h2 ih =>
            refine h1 (?_ : _ ≤ _)
            push_cast
            linarith
        have h3 : (m : ℝ) * t ≤ Nat.card W * t :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) ht
        linarith [h2 b h]
  exact absurd ((key _ le_rfl).trans (Set.ncard_le_card _)) (by omega)

/-- The levels of a family with permuted indices. -/
theorem scaleLevel_comp_equiv (v : W → ℝ) (t : ℝ) (e : W ≃ W) (a : W) :
    scaleLevel (v ∘ e) t a = scaleLevel v t (e a) := by
  have h : {c | ScaleReach (v ∘ e) t a c} = e.symm '' {c | ScaleReach v t (e a) c} := by
    ext c
    rw [e.symm.image_eq_preimage_symm]
    constructor
    · exact fun h => Relation.ReflTransGen.lift e (fun _ _ h1 => h1) _ _ h
    · intro h
      have h1 := Relation.ReflTransGen.lift (p := fun i j => (v ∘ e) j ≤ (v ∘ e) i + t) e.symm
        (fun i j h1 => by simpa [Function.onFun] using h1) _ _ h
      simpa [ScaleReach, Function.onFun] using h1
  rw [scaleLevel, h, Set.ncard_image_of_injective _ e.symm.injective, scaleLevel]

/-- **The levels are locally constant** in the numbers and in the scale, as long as the scale is not
one of the differences. -/
theorem eventually_scaleLevel_eq [Finite W] {X : Type*} {l : Filter X} {w : X → W → ℝ} {s : X → ℝ}
    (hw : Tendsto w l (𝓝 v)) (hs : Tendsto s l (𝓝 t)) (h : ∀ a b, v b - v a ≠ t) :
    ∀ᶠ x in l, scaleLevel (w x) (s x) = scaleLevel v t := by
  have h1 : ∀ a b, ∀ᶠ x in l, (w x b ≤ w x a + s x ↔ v b ≤ v a + t) := by
    intro a b
    have h2 := (tendsto_pi_nhds.1 hw b).sub ((tendsto_pi_nhds.1 hw a).add hs)
    rcases lt_trichotomy (v b) (v a + t) with h3 | h3 | h3
    · filter_upwards [h2.eventually_lt_const (sub_neg.2 h3)] with x hx
      exact ⟨fun _ => h3.le, fun _ => (sub_neg.1 hx).le⟩
    · exact absurd (sub_eq_iff_eq_add'.2 h3) (h a b)
    · filter_upwards [h2.eventually_const_lt (sub_pos.2 h3)] with x hx
      exact ⟨fun h4 => absurd h4 (sub_pos.1 hx).not_ge, fun h4 => absurd h4 h3.not_ge⟩
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (h1 a)] with x hx
  funext a
  have : (fun e f => w x f ≤ w x e + s x) = fun e f => v f ≤ v e + t :=
    funext₂ fun e f => propext (hx e f)
  simp only [scaleLevel, ScaleReach, this]

end TopComb.ConvexEquipartitions
