module

public import TopComb.Hom.Functor
public import TopComb.Index.HomTestGraphs

@[expose] public section

/-!
# Paths in Hom complexes

The points of `Hom(r, s)` that are given by homomorphisms `r → s` are its vertices.

* `HomComplex.HomSp.ofRelHom f`: the vertex of `Hom(r, s)` given by a homomorphism `f`.
* `HomComplex.HomSp.exists_path_of_rel`, `HomComplex.HomSp.joined_of_rel`: two points are joined by
  a path if the unions of their supports at related vertices are completely joined by `s`. In
  particular every point is joined to a vertex (`HomComplex.HomSp.exists_joined_ofRelHom`), and
  `ofRelHom f` is joined to `ofRelHom g` if `r a b` implies `s (f a) (g b)` and `s (g a) (f b)`
  (`HomComplex.HomSp.joined_ofRelHom_of_rel`). This holds if `f` and `g` differ in one value only
  (`HomComplex.HomSp.joined_ofRelHom_of_eq_off`).
* `HomComplex.HomSp.pathConnectedSpace_edge`: for a connected graph `G` that is not bipartite the
  space `Hom(K₂, G)` is path-connected.
* `HomComplex.HomSp.mapHomeomorph`: if every homomorphism `r → s'` comes from a homomorphism `r → s`
  through an injective homomorphism `i : s → s'`, then `i` induces a homeomorphism
  `Hom(r, s) ≅ Hom(r, s')`, for `r` without loops.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, pp. 341–346.
-/

noncomputable section

namespace TopComb.HomComplex.HomSp

open Finset

variable {V W W' : Type} [Fintype W] [Fintype W'] {r : V → V → Prop} {s : W → W → Prop}
  {s' : W' → W' → Prop}

/-! ### Vertices -/

open scoped Classical in
/-- The indicator functions of the values of a homomorphism form a point of the Hom complex. -/
theorem single_mem_homRelSet (f : r →r s) :
    (fun v => Pi.single (f v) 1 : V → W → ℝ) ∈ homRelSet r s := by
  refine ⟨fun v w => ?_, fun v => by simp, fun a b hab u w hu hw => ?_⟩
  · by_cases h : w = f v
    · subst h; simp
    · simp [h]
  · have hu' : u = f a := by by_contra h; simp [h] at hu
    have hw' : w = f b := by by_contra h; simp [h] at hw
    rw [hu', hw']
    exact f.map_rel hab

open scoped Classical in
/-- The vertex of `Hom(r, s)` given by a homomorphism `f : r → s`: the probability vector of `v` is
concentrated in `f v`. -/
def ofRelHom (f : r →r s) : HomSp r s :=
  mk (fun v => Pi.single (f v) 1) (single_mem_homRelSet f)

/-- The support of a vertex. -/
@[simp] theorem pt_ofRelHom_ne_zero {f : r →r s} {v : V} {w : W} :
    (ofRelHom f).pt v w ≠ 0 ↔ w = f v := by
  classical
  have h : (ofRelHom f).pt v = Pi.single (f v) 1 := by
    rw [ofRelHom, pt_mk]
  by_cases hw : w = f v
  · subst hw; simp [h]
  · simp [h, hw]

/-- A point whose supports are the values of a homomorphism is the vertex given by it. -/
theorem eq_ofRelHom {x : HomSp r s} {f : r →r s} (h : ∀ v w, x.pt v w ≠ 0 → w = f v) :
    x = ofRelHom f := by
  have key {y : HomSp r s} (hy : ∀ v w, y.pt v w ≠ 0 → w = f v) (v : V) : y.pt v (f v) = 1 := by
    rw [← y.sum_pt v]
    exact (sum_eq_single_of_mem _ (mem_univ _) fun w _ hw => by_contra fun hne =>
      hw (hy v w hne)).symm
  have hf : ∀ v w, (ofRelHom f).pt v w ≠ 0 → w = f v := fun v w => pt_ofRelHom_ne_zero.mp
  refine ext (funext fun v => funext fun w => ?_)
  by_cases hw : w = f v
  · rw [hw, key h, key hf]
  · rw [by_contra fun hne => hw (h v w hne), by_contra fun hne => hw (hf v w hne)]

theorem ofRelHom_injective : Function.Injective (ofRelHom : (r →r s) → HomSp r s) :=
  fun _ _ h => RelHom.ext fun _ => pt_ofRelHom_ne_zero.mp (h ▸ pt_ofRelHom_ne_zero.mpr rfl)

/-- **Segments in Hom complexes.** If the unions of the supports of two points at related vertices
are completely joined, the segment between the points is a path in `Hom(r, s)`. The common support
of the two points is contained in the support of every point of the path. -/
theorem exists_path_of_rel {x y : HomSp r s} (h : ∀ a b, r a b → ∀ u w,
    (x.pt a u ≠ 0 ∨ y.pt a u ≠ 0) → (x.pt b w ≠ 0 ∨ y.pt b w ≠ 0) → s u w) :
    ∃ γ : Path x y, ∀ t v w, x.pt v w ≠ 0 → y.pt v w ≠ 0 → (γ t).pt v w ≠ 0 := by
  have hs (t : unitInterval) (v : V) (w : W)
      (hw : (1 - (t : ℝ)) * x.pt v w + t * y.pt v w ≠ 0) : x.pt v w ≠ 0 ∨ y.pt v w ≠ 0 := by
    by_contra! hc
    simp [hc.1, hc.2] at hw
  let c (t : unitInterval) : HomSp r s := mk
    (fun v w => (1 - (t : ℝ)) * x.pt v w + t * y.pt v w)
    ⟨fun v w => add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (x.pt_nonneg v w))
        (mul_nonneg t.2.1 (y.pt_nonneg v w)),
      fun v => by rw [sum_add_distrib, ← mul_sum, ← mul_sum, x.sum_pt, y.sum_pt]; ring,
      fun a b hab u w hu hw => h a b hab u w (hs t a u hu) (hs t b w hw)⟩
  have hc : Continuous c := continuous_of_continuous_pt <| continuous_pi fun v =>
    continuous_pi fun w => ((continuous_const.sub continuous_subtype_val).mul
      continuous_const).add (continuous_subtype_val.mul continuous_const)
  refine ⟨⟨⟨c, hc⟩, HomSp.ext ?_, HomSp.ext ?_⟩, fun t v w hx hy => ?_⟩
  · funext v w
    change (1 - (0 : ℝ)) * x.pt v w + 0 * y.pt v w = _
    ring
  · funext v w
    change (1 - (1 : ℝ)) * x.pt v w + 1 * y.pt v w = _
    ring
  · change (1 - (t : ℝ)) * x.pt v w + t * y.pt v w ≠ 0
    have hx' := lt_of_le_of_ne (x.pt_nonneg v w) hx.symm
    have hy' := lt_of_le_of_ne (y.pt_nonneg v w) hy.symm
    have h0 := t.2.1
    have h1 := t.2.2
    rcases eq_or_lt_of_le h0 with h0 | h0
    · rw [← h0]; simpa using hx
    · have := mul_pos h0 hy'
      have := mul_nonneg (sub_nonneg.2 h1) hx'.le
      linarith

/-- Two points are joined by a segment if the unions of their supports at related vertices are
completely joined. -/
theorem joined_of_rel {x y : HomSp r s} (h : ∀ a b, r a b → ∀ u w, (x.pt a u ≠ 0 ∨ y.pt a u ≠ 0) →
    (x.pt b w ≠ 0 ∨ y.pt b w ≠ 0) → s u w) : Joined x y :=
  let ⟨γ, _⟩ := exists_path_of_rel h
  ⟨γ⟩

/-- A point is joined to every vertex of its cell. -/
theorem joined_ofRelHom {x : HomSp r s} {f : r →r s} (h : ∀ v, x.pt v (f v) ≠ 0) :
    Joined x (ofRelHom f) := by
  refine joined_of_rel fun a b hab u w hu hw => ?_
  simp only [pt_ofRelHom_ne_zero] at hu hw
  refine x.rel hab (hu.elim id ?_) (hw.elim id ?_)
  · rintro rfl; exact h a
  · rintro rfl; exact h b

/-- Every point is joined to a vertex. -/
theorem exists_joined_ofRelHom (x : HomSp r s) : ∃ f : r →r s, Joined x (ofRelHom f) := by
  choose c hc using x.exists_pt_ne_zero
  exact ⟨⟨c, fun h => x.rel h (hc _) (hc _)⟩, joined_ofRelHom hc⟩

/-- Two vertices `f` and `g` are joined by a segment if `f a` is related to `g b` and `g a` to `f b`
whenever `a` is related to `b`. -/
theorem joined_ofRelHom_of_rel {f g : r →r s} (h : ∀ a b, r a b → s (f a) (g b) ∧ s (g a) (f b)) :
    Joined (ofRelHom f) (ofRelHom g) := by
  refine joined_of_rel fun a b hab u w hu hw => ?_
  simp only [pt_ofRelHom_ne_zero] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  exacts [f.map_rel hab, (h a b hab).1, (h a b hab).2, g.map_rel hab]

/-- Two vertices of `Hom(r, s)` that differ in the value at one vertex of `r` only are joined, for
`r` without loops. -/
theorem joined_ofRelHom_of_eq_off [Std.Irrefl r] {f g : r →r s} (v : V)
    (h : ∀ u, u ≠ v → f u = g u) : Joined (ofRelHom f) (ofRelHom g) := by
  refine joined_ofRelHom_of_rel fun a b hab => ?_
  by_cases hb : b = v
  · have ha : a ≠ v := fun ha => irrefl v (ha ▸ hb ▸ hab)
    exact ⟨h a ha ▸ g.map_rel hab, h a ha ▸ f.map_rel hab⟩
  · exact ⟨h b hb ▸ f.map_rel hab, h b hb ▸ g.map_rel hab⟩

/-- The space `Hom(r, s)` is path-connected if all its vertices are joined to one of them. -/
theorem pathConnectedSpace_of_ofRelHom (f₀ : r →r s)
    (h : ∀ f, Joined (ofRelHom f) (ofRelHom f₀)) : PathConnectedSpace (HomSp r s) := by
  have key (x : HomSp r s) : Joined x (ofRelHom f₀) :=
    let ⟨f, hf⟩ := x.exists_joined_ofRelHom
    hf.trans (h f)
  exact ⟨⟨ofRelHom f₀⟩, fun x y => (key x).trans (key y).symm⟩

/-! ### Edges of a graph -/

section Edge

variable {G : SimpleGraph W}

/-- The vertex of `Hom(K₂, G)` given by the directed edge `(u, v)`. -/
def ofAdj {u v : W} (h : G.Adj u v) : HomSp (⊤ : SimpleGraph (Fin 2)).Adj G.Adj :=
  ofRelHom (edgeHom h)

/-- The homomorphisms `K₂ → G` are the directed edges of `G`. -/
theorem exists_ofAdj_eq (f : (⊤ : SimpleGraph (Fin 2)).Adj →r G.Adj) :
    ∃ (u v : W) (h : G.Adj u v), ofAdj h = ofRelHom f :=
  ⟨f 0, f 1, f.map_rel (by simp), congrArg ofRelHom <| RelHom.ext fun i => by
    fin_cases i <;> rfl⟩

private theorem joined_edge {f g : (⊤ : SimpleGraph (Fin 2)).Adj →r G.Adj}
    (h : G.Adj (f 0) (g 1)) (h' : G.Adj (g 0) (f 1)) : Joined (ofRelHom f) (ofRelHom g) := by
  refine joined_ofRelHom_of_rel fun a b hab => ?_
  have h2 : ∀ a b : Fin 2, a ≠ b → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by decide
  rcases h2 a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨h, h'⟩, ⟨h'.symm, h.symm⟩]

/-- Two directed edges with the same first vertex are joined. -/
theorem joined_ofAdj_right {u v w : W} (h : G.Adj u v) (h' : G.Adj u w) :
    Joined (ofAdj h) (ofAdj h') := joined_edge h' h

/-- Two directed edges with the same second vertex are joined. -/
theorem joined_ofAdj_left {u v w : W} (h : G.Adj u v) (h' : G.Adj w v) :
    Joined (ofAdj h) (ofAdj h') := joined_edge h h'

/-- If two directed edges are joined, so are the opposite edges. -/
theorem joined_ofAdj_symm {u v u' v' : W} {h : G.Adj u v} {h' : G.Adj u' v'}
    (H : Joined (ofAdj h) (ofAdj h')) : Joined (ofAdj h.symm) (ofAdj h'.symm) := by
  have key {u v : W} (h : G.Adj u v) :
      comap (swapInvolution 0).toRelHom (ofAdj h) = ofAdj h.symm := by
    refine HomSp.ext (funext fun i => ?_)
    have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases h2 i with rfl | rfl <;> rfl
  rw [← key h, ← key h']
  exact H.map (comap (s := G.Adj) (swapInvolution 0).toRelHom).continuous

/-- **`Hom(K₂, G)` is path-connected** for a connected graph `G` that is not bipartite. -/
theorem pathConnectedSpace_edge (hG : G.Connected) (h2 : ¬ G.Colorable 2) :
    PathConnectedSpace (HomSp (⊤ : SimpleGraph (Fin 2)).Adj G.Adj) := by
  classical
  -- a directed edge
  obtain ⟨u, v, huv⟩ : ∃ u v, G.Adj u v := by
    by_contra! h
    exact h2 ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {a b} hab => (h a b hab).elim⟩
  -- the vertices reached as first and as second vertices
  let A (x : W) : Prop := ∃ (y : W) (h : G.Adj x y), Joined (ofAdj huv) (ofAdj h)
  let B (x : W) : Prop := ∃ (y : W) (h : G.Adj y x), Joined (ofAdj huv) (ofAdj h)
  have hAB {x y : W} (h : G.Adj x y) : A x → B y := fun ⟨_, h', H⟩ =>
    ⟨x, h, H.trans (joined_ofAdj_right h' h)⟩
  have hBA {x y : W} (h : G.Adj x y) : B x → A y := fun ⟨_, h', H⟩ =>
    ⟨x, h.symm, H.trans (joined_ofAdj_left h' h.symm)⟩
  have hor (x : W) : A x ∨ B x := by
    obtain ⟨p⟩ := hG.preconnected u x
    have step {a b : W} (p : G.Walk a b) : A a ∨ B a → A b ∨ B b := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun H => ih (H.symm.imp (hBA h) (hAB h))
    exact step p (Or.inl ⟨v, huv, Joined.refl _⟩)
  -- some vertex is reached in both ways
  obtain ⟨x, ⟨y, hxy, H⟩, ⟨z, hzx, H'⟩⟩ : ∃ x, A x ∧ B x := by
    by_contra! h
    refine h2 ⟨SimpleGraph.Coloring.mk (fun x => if A x then 0 else 1) fun {a b} hab he => ?_⟩
    by_cases ha : A a
    · have hb : ¬ A b := fun hb => h b hb (hAB hab ha)
      simp [ha, hb] at he
    · have hb : A b := hBA hab ((hor a).resolve_left ha)
      simp [ha, hb] at he
  have hflip : Joined (ofAdj huv) (ofAdj huv.symm) :=
    (H'.trans (joined_ofAdj_left hzx hxy.symm)).trans (joined_ofAdj_symm H).symm
  refine pathConnectedSpace_of_ofRelHom (edgeHom huv) fun f => ?_
  obtain ⟨a, b, hab, he⟩ := exists_ofAdj_eq f
  rw [← he]
  refine Joined.symm (x := ofAdj huv) ?_
  rcases hor a with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · exact h.trans (joined_ofAdj_right hc hab)
  · exact hflip.trans ((joined_ofAdj_symm h).trans (joined_ofAdj_right hc.symm hab))

end Edge

/-! ### Homomorphisms that factor through a smaller relation -/

section Factor

variable [DecidableEq W']

/-- If every homomorphism `r → s'` factors through the injective homomorphism `i : s → s'`, then `i`
induces a surjective map of Hom complexes, for `r` without loops. -/
theorem map_surjective_of_factor [Std.Irrefl r] {i : s →r s'} (hi : Function.Injective i)
    (h : ∀ φ : r →r s', ∃ ψ : r →r s, ∀ v, i (ψ v) = φ v) :
    Function.Surjective (map (r := r) i) := by
  classical
  intro y
  choose c hc using y.exists_pt_ne_zero
  -- change the choice at one vertex
  have hφ (φ : V → W') (hφ : ∀ v, y.pt v (φ v) ≠ 0) : ∃ ψ : r →r s, ∀ v, i (ψ v) = φ v :=
    h ⟨φ, fun hab => y.rel hab (hφ _) (hφ _)⟩
  have hrange (v : V) (w : W') (hw : y.pt v w ≠ 0) : w ∈ Set.range i := by
    obtain ⟨ψ, hψ⟩ := hφ (Function.update c v w) fun u => by
      by_cases hu : u = v
      · subst hu; simpa using hw
      · simpa [hu] using hc u
    exact ⟨ψ v, by simpa using hψ v⟩
  have hsum (v : V) : ∑ w, y.pt v (i w) = 1 := by
    rw [← y.sum_pt v]
    refine (sum_map univ ⟨i, hi⟩ (y.pt v)).symm.trans ?_
    refine sum_subset (subset_univ _) fun w _ hw => ?_
    by_contra hne
    obtain ⟨u, rfl⟩ := hrange v w hne
    exact hw (mem_map_of_mem ⟨i, hi⟩ (mem_univ u))
  let x : HomSp r s := mk (fun v w => y.pt v (i w))
    ⟨fun v w => y.pt_nonneg v _, hsum, fun a b hab u w hu hw => by
      have hne : a ≠ b := by rintro rfl; exact irrefl a hab
      obtain ⟨ψ, hψ⟩ := hφ (Function.update (Function.update c a (i u)) b (i w)) fun v => by
        by_cases hb : v = b
        · subst hb; simpa using hw
        · by_cases ha : v = a
          · subst ha; simpa [hb] using hu
          · simpa [ha, hb] using hc v
      have h1 : ψ a = u := hi (by simpa [hne] using hψ a)
      have h2 : ψ b = w := hi (by simpa using hψ b)
      exact h1 ▸ h2 ▸ ψ.map_rel hab⟩
  refine ⟨x, ext <| funext fun v => funext fun w => ?_⟩
  by_cases hw : w ∈ Set.range i
  · obtain ⟨u, rfl⟩ := hw
    exact pt_map_apply hi x v u
  · refine Eq.trans ?_ (by_contra fun hne => hw (hrange v w fun h => hne h.symm))
    exact (sum_congr (filter_false_of_mem fun u _ h => hw ⟨u, h⟩) fun _ _ => rfl).trans sum_empty

/-- **Homomorphisms that factor through a smaller relation.** Let `i : s → s'` be an injective
homomorphism such that every homomorphism `r → s'` is the composition of `i` with a homomorphism
`r → s`, and let `r` have no loops. Then `i` induces a homeomorphism `Hom(r, s) ≅ Hom(r, s')`. -/
def mapHomeomorph [Std.Irrefl r] (i : s →r s') (hi : Function.Injective i)
    (h : ∀ φ : r →r s', ∃ ψ : r →r s, ∀ v, i (ψ v) = φ v) : HomSp r s ≃ₜ HomSp r s' :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (map (r := r) i) ⟨map_injective hi, map_surjective_of_factor hi h⟩)
    (map (r := r) i).continuous

@[simp] theorem mapHomeomorph_apply [Std.Irrefl r] (i : s →r s') (hi : Function.Injective i)
    (h : ∀ φ : r →r s', ∃ ψ : r →r s, ∀ v, i (ψ v) = φ v) (x : HomSp r s) :
    mapHomeomorph i hi h x = map i x := rfl

end Factor

end TopComb.HomComplex.HomSp
