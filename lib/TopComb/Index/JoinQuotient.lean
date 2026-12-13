module

public import TopComb.Index.JoinMaps

@[expose] public section

/-!
# Index and coindex bounds from join parameters

A quotient presentation of a join allows equivariant maps to spheres to descend from the
product of the two factors and an interval. Equivariant maps from spheres give maps in the
opposite direction by the same join parametrization.

The index bound is Proposition 5.3.2(iii) of J. Matoušek,
*Using the Borsuk–Ulam Theorem*. The coindex bound is the case `p = 2` of
Proposition 3.1(3) of arXiv:2012.15372 and follows by joining the sphere witnesses.
-/

noncomputable section

open Topology

namespace TopComb

open Examples SphereJoin

variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace J]
  {τX : X → X} {τY : Y → Y} {τJ : J → J}

/-- **The index of a join is at most the sum of the indices plus one.**
Proposition 5.3.2(iii) of J. Matoušek, *Using the Borsuk–Ulam Theorem*, in a quotient
presentation of the join. The fiber hypothesis states that only the unused coordinates at
the endpoints may be identified. -/
theorem indexLE_of_joinQuotient
    (q : C(X × Y × Interval, J)) (hq : IsQuotientMap q)
    (hflip : ∀ p, q (τX p.1, τY p.2.1, p.2.2) = τJ (q p))
    (hfibers : ∀ p p', q p = q p' →
      (p.2.2 : ℝ) = p'.2.2 ∧
        (p.2.2.val < 1 → p.1 = p'.1) ∧ (0 < p.2.2.val → p.2.1 = p'.2.1))
    {a b : ℕ} (hX : IndexLE τX a) (hY : IndexLE τY b) :
    IndexLE τJ (a + b + 1) := by
  obtain ⟨u, hu, huτ⟩ := hX
  obtain ⟨v, hv, hvτ⟩ := hY
  let f : C(X, Sphere a) :=
    ⟨fun x => ⟨u x, by simpa using hu x⟩,
      u.continuous.subtype_mk (fun x => by simpa using hu x)⟩
  let g : C(Y, Sphere b) :=
    ⟨fun y => ⟨v y, by simpa using hv y⟩,
      v.continuous.subtype_mk (fun y => by simpa using hv y)⟩
  have hf (x : X) : f (τX x) = -f x := Subtype.ext (huτ x)
  have hg (y : Y) : g (τY y) = -g y := Subtype.ext (hvτ y)
  let F : C(X × Y × Interval, Sphere (a + b + 1)) :=
    ⟨fun p => SphereJoin.map (f p.1, g p.2.1, p.2.2),
      (continuous_map a b).comp
        ((f.continuous.comp continuous_fst).prodMk
          ((g.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd))⟩
  have hFflip (p : X × Y × Interval) :
      F (τX p.1, τY p.2.1, p.2.2) = -F p := by
    change SphereJoin.map (f (τX p.1), g (τY p.2.1), p.2.2) =
      -SphereJoin.map (f p.1, g p.2.1, p.2.2)
    rw [hf, hg]
    exact map_flip (f p.1, g p.2.1, p.2.2)
  have fibers : Function.FactorsThrough F q := by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ h
    obtain ⟨ht, hx, hy⟩ := hfibers _ _ h
    have he : t' = t := Subtype.ext ht.symm
    subst t'
    change t.val < 1 → x = x' at hx
    change 0 < t.val → y = y' at hy
    change SphereJoin.map (f x, g y, t) = SphereJoin.map (f x', g y', t)
    rcases eq_or_lt_of_le t.2.1 with hzero | hpos
    · rw [hx (by linarith)]
      exact map_zero _ _ _ _ hzero.symm
    rcases lt_or_eq_of_le t.2.2 with hlt | hone
    · rw [hx hlt, hy hpos]
    · rw [hy hpos]
      exact map_one _ _ _ _ hone
  let G := hq.lift F fibers
  have on_map (p : X × Y × Interval) : G (q p) = F p :=
    ContinuousMap.congr_fun (hq.lift_comp F fibers) p
  have hG (j : J) : G (τJ j) = -G j := by
    obtain ⟨p, rfl⟩ := hq.surjective j
    rw [← hflip p, on_map, on_map, hFflip]
  refine ⟨⟨fun j => (G j).val, continuous_subtype_val.comp G.continuous⟩, ?_, ?_⟩
  · intro j
    change ‖(G j).val‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using (G j).property
  · intro j
    exact congrArg Subtype.val (hG j)

/-- **The coindex of a join is at least the sum of the coindices plus one.**
Joining the two sphere witnesses and descending the sphere-join parameters gives this
bound. This is the join-map argument of Proposition 3.1(3) of arXiv:2012.15372 for `p = 2`;
footnote 5 specifies the endpoint identifications. -/
theorem coindexGE_of_joinMap
    (q : C(X × Y × Interval, J))
    (hflip : ∀ p, q (τX p.1, τY p.2.1, p.2.2) = τJ (q p))
    (h0 : ∀ x (y y' : Y) (t : Interval), t.val = 0 → q (x, y, t) = q (x, y', t))
    (h1 : ∀ x x' (y : Y) (t : Interval), t.val = 1 → q (x, y, t) = q (x', y, t))
    {a b : ℕ} (hX : CoindexGE τX a) (hY : CoindexGE τY b) :
    CoindexGE τJ (a + b + 1) := by
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  let F : C(Domain a b, J) := q.comp
    ⟨fun p => (f p.1, g p.2.1, p.2.2),
      (f.continuous.comp continuous_fst).prodMk
        ((g.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)⟩
  refine coindexGE_of_sphereJoin F ?_ ?_ ?_
  · intro p
    change q (f (-p.1), g (-p.2.1), p.2.2) = τJ (q (f p.1, g p.2.1, p.2.2))
    rw [hf, hg]
    exact hflip (f p.1, g p.2.1, p.2.2)
  · intro x y y' t ht
    exact h0 (f x) (g y) (g y') t ht
  · intro x x' y t ht
    exact h1 (f x) (f x') (g y) t ht

end TopComb
