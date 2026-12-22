module

public import TopComb.TransformationGroups.LashofLog
public import TopComb.TransformationGroups.HaarIntegral

/-!
# Averaging the variation of a cocycle

A based logarithm converts a multiplicative identity into an additive identity
without an ambiguity in the period lattice. Haar integration then solves two
descent problems. For injectivity we average the logarithm of the variation of
a trivialization. For surjectivity we average the logarithm of the variation of
the action itself. In both cases the original data need only be continuous after
taking the indicated ratios.
-/

@[expose] public section

noncomputable section

open Topology Filter ContinuousMap MeasureTheory

namespace TopComb.Lashof

variable {G A X E Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] {n : ℕ}

local notation "V" => Fin n → ℝ

private def entry (f : C(G × Y, V)) (y : Y) (i : Fin n) : C(G, ℝ) :=
  ⟨fun g => f (g, y) i, by fun_prop⟩

private def mean (f : C(G × Y, V)) : C(Y, V) where
  toFun y i := haarIntegral G (entry f y i)
  continuous_toFun := by
    borelize G
    apply continuous_pi
    intro i
    simp only [haarIntegral_eq_integral]
    exact continuous_integral_of_compactSpace (μ := TauCeti.haarProb G)
      (fun z : G × Y => f z i) (by fun_prop)

private theorem mean_const (r : ℝ) : haarIntegral G (ContinuousMap.const G r) = r := by
  borelize G
  rw [haarIntegral_eq_integral]
  simp

private theorem mean_left (f : C(G × Y, V)) (y z : Y) (h : G) (v : V)
    (he : ∀ g, f (h * g, y) = f (g, z) + v) :
    mean f y = mean f z + v := by
  funext i
  have hu : (entry f y i).comp (ContinuousMap.mulLeft h) =
      entry f z i + ContinuousMap.const G (v i) :=
    ContinuousMap.ext fun g => congrFun (he g) i
  change haarIntegral G (entry f y i) = haarIntegral G (entry f z i) + v i
  rw [← haarIntegral_comp_mulLeft h, hu, map_add, mean_const]

private theorem mean_right (f : C(G × Y, V)) (y z w : Y) (h : G) (v : V)
    (he : ∀ g, f (g * h, y) = f (g, z) - f (g, w) + v) :
    mean f y = mean f z - mean f w + v := by
  funext i
  have hu : (entry f y i).comp (ContinuousMap.mulRight h) =
      entry f z i - entry f w i + ContinuousMap.const G (v i) :=
    ContinuousMap.ext fun g => congrFun (he g) i
  change haarIntegral G (entry f y i) = haarIntegral G (entry f z i) -
    haarIntegral G (entry f w i) + v i
  rw [← haarIntegral_comp_mulRight h, hu, map_add, map_sub, mean_const]

variable [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TopologicalSpace E] [PreconnectedSpace E] [MulAction G E] [ContinuousSMul G E]
  [TopologicalSpace X] [MulAction G X] (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
  (o : E) (hE : (ContinuousMap.const E o).Homotopic (ContinuousMap.id E))

include hA hE in
/-- Average a variation along the orbit of the chosen point. The resulting function
on `X` has exactly the prescribed ratio under translation. -/
theorem average_trivialization (f : C(E × X, A))
    (h0 : ∀ x, f (o, x) = 1)
    (he : ∀ (h : G) e x, f (h • e, h • x) / f (h • o, h • x) = f (e, x)) :
    ∃ M : C(X, A), ∀ (h : G) x, M (h • x) = M x * f (h • o, h • x) := by
  obtain ⟨m, ⟨c⟩⟩ := exists_coordinates A hA
  obtain ⟨L, hL0, hL⟩ := exists_logarithm c o hE f h0
  have hv (h : G) (x : X) (e : E) :
      L (h • e, h • x) - L (h • o, h • x) = L (e, x) := by
    have hh : (fun z => L (h • z, h • x) - L (h • o, h • x)) =
        (fun z => L (z, x)) := by
      refine logarithm_unique c (by fun_prop) (by fun_prop) (fun z => ?_) o ?_
      · rw [exponential_sub, hL, hL, hL, he]
      · rw [hL0, sub_self]
    exact congrFun hh e
  let F : C(G × X, Fin m → ℝ) := ⟨fun z => L (z.1 • o, z.2), by fun_prop⟩
  refine ⟨(exponential c).comp (mean F), fun h x => ?_⟩
  have hm := mean_left F (h • x) x h (L (h • o, h • x)) (fun g => by
    change L ((h * g) • o, h • x) = L (g • o, x) + _
    rw [mul_smul]
    exact sub_eq_iff_eq_add.mp (hv h x _))
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hm, exponential_add, hL]

include hA hE in
/-- Average a normalized action cocycle. Its dependence on the auxiliary contractible
space can be removed by a continuous change of coordinates. -/
theorem average_cocycle (f : C(E × G × X, A))
    (h0 : ∀ g x, f (o, g, x) = 1)
    (he : ∀ e (g h : G) x, f (e, g * h, x) =
      f (h • e, g, h • x) / f (h • o, g, h • x) * f (e, h, x)) :
    ∃ M : C(E × X, A), ∀ e (h : G) x, M (e, x) =
      M (h • e, h • x) / M (h • o, h • x) * f (e, h, x) := by
  obtain ⟨m, ⟨c⟩⟩ := exists_coordinates A hA
  obtain ⟨L, hL0, hL⟩ := exists_logarithm c o hE f (fun y => h0 y.1 y.2)
  have hv (g h : G) (x : X) (e : E) :
      L (e, g * h, x) = L (h • e, g, h • x) - L (h • o, g, h • x) + L (e, h, x) := by
    have hh : (fun z => L (z, g * h, x)) =
        (fun z => L (h • z, g, h • x) - L (h • o, g, h • x) + L (z, h, x)) := by
      refine logarithm_unique c (by fun_prop) (by fun_prop) (fun z => ?_) o ?_
      · rw [exponential_add, exponential_sub, hL, hL, hL, hL, he]
      · rw [hL0, sub_self, hL0, add_zero]
    exact congrFun hh e
  let F : C(G × E × X, Fin m → ℝ) := ⟨fun z => L (z.2.1, z.1, z.2.2), by fun_prop⟩
  refine ⟨(exponential c).comp (mean F), fun e h x => ?_⟩
  have hm := mean_right F (e, x) (h • e, h • x) (h • o, h • x) h (L (e, h, x))
    (fun g => hv g h x e)
  simp only [ContinuousMap.comp_apply, hm, exponential_add, exponential_sub, hL]

end TopComb.Lashof
