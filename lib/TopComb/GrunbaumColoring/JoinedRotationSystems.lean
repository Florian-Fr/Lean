module

public import TopComb.GrunbaumColoring.RotationSystems
public import TopComb.GrunbaumColoring.VertexJoins

/-!
# Joining two embeddings at a vertex

Let `K` and `L` be graphs in oriented surfaces, and let `D` be a join of `K` and `L` at the vertices
`z` and `z'` such that the bijection between the neighbours reverses the cyclic orders. If small
disks around `z` and `z'` are removed and the boundary circles are joined by a tube, along which the
edges between the two sides are drawn, then `D` is embedded in the connected sum of the two
surfaces. This file constructs the rotation system of this embedding and describes its faces.

* `TopComb.GrunbaumColoring.IsVertexJoin.ReversesOrder`: the condition on the cyclic orders.
* `TopComb.GrunbaumColoring.IsVertexJoin.rotationSystem`: the joined rotation system.
* `TopComb.GrunbaumColoring.IsVertexJoin.sameFace_dartI_iff`: two darts of `K` that do not start at
  `z` belong to the same face of the join if and only if they belong to the same face of `K`.
* `TopComb.GrunbaumColoring.IsVertexJoin.sameFace_dartI_dartJ_iff`: the faces of `K` at `z` merge
  with the faces of `L` at `z'`.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Lemma 1.
-/

@[expose] public section

open Equiv.Perm

namespace TopComb.GrunbaumColoring

variable {V W U : Type*}

namespace IsVertexJoin

variable {K : SimpleGraph V} {z : V} {L : SimpleGraph W} {z' : W} {p : V → W} {q : W → V}
  {D : SimpleGraph U} {i : V → U} {j : W → U}

/-- The bijection `p` between the neighbours of `z` and `z'` **reverses the cyclic orders**: if `x'`
follows `x` at `z`, then `p x` follows `p x'` at `z'`. -/
def ReversesOrder (_ : IsVertexJoin K z L z' p q D i j) (R : RotationSystem K)
    (S : RotationSystem L) : Prop :=
  ∀ (d : K.Dart) (e : L.Dart), d.fst = z → e.fst = z' → e.snd = p (R.next d).snd →
    (S.next e).snd = p d.snd

/-- The two parts of a permutation of a disjoint union have their own cycles. -/
theorem _root_.TopComb.GrunbaumColoring.sameCycle_sumCongr {α β : Type*} {f : Equiv.Perm α}
    {g : Equiv.Perm β} : (∀ {x y}, f.SameCycle x y →
      SameCycle (Equiv.sumCongr f g) (.inl x) (.inl y)) ∧
    ∀ {x y}, g.SameCycle x y → SameCycle (Equiv.sumCongr f g) (.inr x) (.inr y) := by
  have h : ∀ n : ℤ, (Equiv.sumCongr f g : Equiv.Perm (α ⊕ β)) ^ n =
      Equiv.sumCongr (f ^ n) (g ^ n) := fun n =>
    (map_zpow (Equiv.Perm.sumCongrHom α β) (f, g) n).symm
  constructor <;> rintro x y ⟨n, rfl⟩ <;> exact ⟨n, by rw [h]; rfl⟩

section Darts

variable (h : IsVertexJoin K z L z' p q D i j)

open Classical in
/-- The dart of the join that corresponds to a dart of `K` whose first vertex is not `z`. -/
noncomputable def dartI (d : K.Dart) (hd : d.fst ≠ z) : D.Dart :=
  ⟨(i d.fst, if d.snd = z then j (p d.fst) else i d.snd), h.adj_ite hd d.adj⟩

/-- The dart of the join that corresponds to a dart of `L` whose first vertex is not `z'`. -/
noncomputable def dartJ (e : L.Dart) (he : e.fst ≠ z') : D.Dart := h.symm.dartI e he

@[simp]
theorem fst_dartI (d : K.Dart) (hd : d.fst ≠ z) : (h.dartI d hd).fst = i d.fst := rfl

@[simp]
theorem fst_dartJ (e : L.Dart) (he : e.fst ≠ z') : (h.dartJ e he).fst = j e.fst := rfl

theorem dartI_injective {d d' : K.Dart} {hd : d.fst ≠ z} {hd' : d'.fst ≠ z}
    (he : h.dartI d hd = h.dartI d' hd') : d = d' := by
  classical
  have h1 : d.fst = d'.fst := h.inj_i _ _ hd hd' (congrArg (fun d => d.fst) he)
  have h2 := congrArg (fun d => d.snd) he
  obtain ⟨⟨x, w⟩, hxw⟩ := d
  obtain ⟨⟨x', w'⟩, hxw'⟩ := d'
  obtain rfl : x = x' := h1
  exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (h.injOn_ite x hxw hxw' h2))

theorem dartI_ne_dartJ (d : K.Dart) (hd : d.fst ≠ z) (e : L.Dart) (he : e.fst ≠ z') :
    h.dartI d hd ≠ h.dartJ e he :=
  fun h1 => h.disjoint _ _ hd he (congrArg (fun d => d.fst) h1)

/-- Every dart of the join comes from `K` or from `L`. -/
theorem dart_cases (g : D.Dart) : (∃ d hd, h.dartI d hd = g) ∨ ∃ e he, h.dartJ e he = g := by
  classical
  obtain ⟨⟨u, u'⟩, hu⟩ := g
  rcases h.cover u with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · have h1 : u' ∈ D.neighborSet (i x) := hu
    rw [h.neighborSet_i hx] at h1
    obtain ⟨w, hw, rfl⟩ := h1
    exact .inl ⟨⟨(x, w), hw⟩, hx, rfl⟩
  · have h1 : u' ∈ D.neighborSet (j y) := hu
    rw [h.symm.neighborSet_i hy] at h1
    obtain ⟨w, hw, rfl⟩ := h1
    exact .inr ⟨⟨(y, w), hw⟩, hy, rfl⟩

theorem symm_dartI_of_ne (d : K.Dart) (hd : d.fst ≠ z) (hd' : d.snd ≠ z) :
    (h.dartI d hd).symm = h.dartI d.symm hd' := by
  classical
  refine SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
  · exact ite_eq_right hd'
  · exact (ite_eq_right hd).symm

/-- The dart `x → z` of `K`, for a neighbour `x` of `z`. -/
def dartTo {x : V} (hx : K.Adj z x) : K.Dart := ⟨(x, z), hx.symm⟩

/-- The edge between the two sides at a neighbour `x` of `z` corresponds to the edge between `x`
and `z` in `K`, and to the edge between `p x` and `z'` in `L`. -/
theorem symm_dartI_dartTo {x : V} (hx : K.Adj z x) :
    (h.dartI (dartTo hx) hx.ne').symm = h.dartJ (dartTo (h.map_p x hx).1) (h.map_p x hx).1.ne' := by
  classical
  refine SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
  · exact ite_eq_left rfl
  · refine Eq.trans ?_ (ite_eq_left rfl).symm
    exact congrArg i (h.map_p x hx).2.symm

/-- A dart that ends at `z` has the form `x → z`. -/
theorem eq_dartTo {d : K.Dart} (hd : d.snd = z) : ∃ x, ∃ hx : K.Adj z x, d = dartTo hx := by
  obtain ⟨⟨x, w⟩, hx⟩ := d
  obtain rfl : w = z := hd
  exact ⟨x, hx.symm, rfl⟩

/-- The darts of the join are the darts of `K` that do not start at `z` and the darts of `L` that
do not start at `z'`. -/
noncomputable def dartSumEquiv : {d : K.Dart // d.fst ≠ z} ⊕ {e : L.Dart // e.fst ≠ z'} ≃ D.Dart :=
  Equiv.ofBijective (Sum.elim (fun d => h.dartI d.1 d.2) fun e => h.dartJ e.1 e.2) (by
    constructor
    · rintro (⟨x, hx⟩ | ⟨y, hy⟩) (⟨x', hx'⟩ | ⟨y', hy'⟩) he
      · exact congrArg _ (Subtype.ext (h.dartI_injective (hd := hx) (hd' := hx') he))
      · exact absurd he (h.dartI_ne_dartJ _ hx _ hy')
      · exact absurd he.symm (h.dartI_ne_dartJ _ hx' _ hy)
      · exact congrArg _ (Subtype.ext (h.symm.dartI_injective (hd := hy) (hd' := hy') he))
    · intro u
      rcases h.dart_cases u with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr ⟨y, hy⟩, rfl⟩)

/-- The cyclic orders of the join: at each remaining vertex the order is the order in `K` or in
`L`. -/
noncomputable def rotationSystem (R : RotationSystem K) (S : RotationSystem L) :
    RotationSystem D where
  next := h.dartSumEquiv.permCongr (Equiv.sumCongr
    (R.next.subtypePerm (p := fun d => d.fst ≠ z) fun d => by rw [R.fst_next])
    (S.next.subtypePerm (p := fun d => d.fst ≠ z') fun d => by rw [S.fst_next]))
  fst_next g := by
    obtain ⟨g | g, rfl⟩ := h.dartSumEquiv.surjective g
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact congrArg i (R.fst_next _)
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact congrArg j (S.fst_next _)
  sameCycle g g' hg := by
    have key : ∀ x, h.dartSumEquiv.permCongr (Equiv.sumCongr
        (R.next.subtypePerm (p := fun d => d.fst ≠ z) fun d => by rw [R.fst_next])
        (S.next.subtypePerm (p := fun d => d.fst ≠ z') fun d => by rw [S.fst_next]))
          (h.dartSumEquiv x) = h.dartSumEquiv (Equiv.sumCongr
        (R.next.subtypePerm (p := fun d => d.fst ≠ z) fun d => by rw [R.fst_next])
        (S.next.subtypePerm (p := fun d => d.fst ≠ z') fun d => by rw [S.fst_next]) x) :=
      fun x => by rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    obtain ⟨g | g, rfl⟩ := h.dartSumEquiv.surjective g <;>
      obtain ⟨g' | g', rfl⟩ := h.dartSumEquiv.surjective g'
    · rw [sameCycle_congr _ key]
      exact sameCycle_sumCongr.1 (sameCycle_subtypePerm.2
        (R.sameCycle _ _ (h.inj_i _ _ g.2 g'.2 hg)))
    · exact absurd hg (h.disjoint _ _ g.2 g'.2)
    · exact absurd hg.symm (h.disjoint _ _ g'.2 g.2)
    · rw [sameCycle_congr _ key]
      exact sameCycle_sumCongr.2 (sameCycle_subtypePerm.2
        (S.sameCycle _ _ (h.inj_j _ _ g.2 g'.2 hg)))

variable (R : RotationSystem K) (S : RotationSystem L)

theorem next_dartI (d : K.Dart) (hd : d.fst ≠ z) : (h.rotationSystem R S).next (h.dartI d hd) =
    h.dartI (R.next d) (by rwa [R.fst_next]) := by
  change h.dartSumEquiv.permCongr _ (h.dartSumEquiv (.inl ⟨d, hd⟩)) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem next_dartJ (d : L.Dart) (hd : d.fst ≠ z') : (h.rotationSystem R S).next (h.dartJ d hd) =
    h.dartJ (S.next d) (by rwa [S.fst_next]) := by
  change h.dartSumEquiv.permCongr _ (h.dartSumEquiv (.inr ⟨d, hd⟩)) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- The construction is symmetric in the two graphs. -/
theorem rotationSystem_symm : h.symm.rotationSystem S R = h.rotationSystem R S := by
  refine RotationSystem.ext (Equiv.ext fun g => ?_)
  rcases h.dart_cases g with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [h.next_dartI]
    exact h.symm.next_dartJ S R d hd
  · rw [h.next_dartJ]
    exact h.symm.next_dartI S R d hd

theorem facePerm_dartI (d : K.Dart) (hd : d.fst ≠ z) (hd' : d.snd ≠ z) :
    (h.rotationSystem R S).facePerm (h.dartI d hd) =
      h.dartI (R.facePerm d) (by rwa [R.fst_facePerm]) := by
  rw [RotationSystem.facePerm_apply, h.symm_dartI_of_ne d hd hd']
  exact h.next_dartI R S d.symm hd'

theorem fst_next_dartTo {x : V} (hx : K.Adj z x) : (R.next (dartTo hx)).fst ≠ z := by
  rw [R.fst_next]
  exact hx.ne'

theorem facePerm_dartTo {x : V} (hx : K.Adj z x) :
    (h.rotationSystem R S).facePerm (h.dartI (dartTo hx) hx.ne') =
      h.dartJ (S.next (dartTo (h.map_p x hx).1)) (fst_next_dartTo S _) := by
  rw [RotationSystem.facePerm_apply, h.symm_dartI_dartTo]
  exact h.next_dartJ R S _ (h.map_p x hx).1.ne'

end Darts

/-! ### The faces of the join -/

section Faces

variable (h : IsVertexJoin K z L z' p q D i j) {R : RotationSystem K} {S : RotationSystem L}

theorem ReversesOrder.symm {h : IsVertexJoin K z L z' p q D i j} (hr : h.ReversesOrder R S) :
    h.symm.ReversesOrder S R := by
  intro e d he hd hde
  have h1 : L.Adj z' (S.next e).snd := by rw [← he, ← S.fst_next]; exact (S.next e).adj
  have h2 : K.Adj z (R.next d).snd := by rw [← hd, ← R.fst_next]; exact (R.next d).adj
  have h3 : L.Adj z' e.snd := by rw [← he]; exact e.adj
  -- the dart from `z'` to the image of the successor of `d`
  have h4 := hr d ⟨(z', p (R.next d).snd), (h.map_p _ h2).1⟩ hd rfl rfl
  rw [hde, (h.map_q _ h1).2] at h4
  have h5 : S.next ⟨(z', p (R.next d).snd), (h.map_p _ h2).1⟩ = S.next e := by
    refine SimpleGraph.Dart.ext _ _ (Prod.ext ?_ h4)
    exact (S.fst_next _).trans ((S.fst_next _).trans he).symm
  have h6 := congrArg (fun e => q e.snd) (S.next.injective h5)
  exact (h.map_p _ h2).2.symm.trans h6

/-- The dart that precedes `y → z` on the other side: if `x' = next x` at `z`, then the face of `L`
with the dart `p x' → z'` continues with `z' → p x`. -/
theorem ReversesOrder.facePerm_dartTo {h : IsVertexJoin K z L z' p q D i j}
    (hr : h.ReversesOrder R S) {x x' : V} (hx : K.Adj z x) (hx' : K.Adj z x')
    (hxx' : R.facePerm (dartTo hx) = (dartTo hx').symm) :
    S.facePerm (dartTo (h.map_p x' hx').1) = (dartTo (h.map_p x hx).1).symm := by
  refine SimpleGraph.Dart.ext _ _ (Prod.ext (S.fst_facePerm _) ?_)
  refine hr (dartTo hx).symm (dartTo (h.map_p x' hx').1).symm rfl rfl ?_
  change p x' = p (R.facePerm (dartTo hx)).snd
  rw [hxx']
  rfl

/-- The successor of a dart that ends at `z`. -/
theorem exists_facePerm_dartTo (R : RotationSystem K) {x : V} (hx : K.Adj z x) :
    ∃ x', ∃ hx' : K.Adj z x', R.facePerm (dartTo hx) = (dartTo hx').symm := by
  have h1 : (R.facePerm (dartTo hx)).symm.snd = z := R.fst_facePerm _
  obtain ⟨x', hx', h2⟩ := eq_dartTo h1
  exact ⟨x', hx', by rw [← h2, SimpleGraph.Dart.symm_symm]⟩

/-- The predecessor of a dart that starts at `z`. -/
theorem exists_dartTo_facePerm (R : RotationSystem K) {x' : V} (hx' : K.Adj z x') :
    ∃ x, ∃ hx : K.Adj z x, R.facePerm (dartTo hx) = (dartTo hx').symm := by
  obtain ⟨d, hd⟩ := R.facePerm.surjective (dartTo hx').symm
  have h1 : d.snd = z := by rw [← R.fst_facePerm, hd]; rfl
  obtain ⟨x, hx, rfl⟩ := eq_dartTo h1
  exact ⟨x, hx, hd⟩

/-- A part of the boundary of a face of `K` that does not meet `z` is a part of the boundary of a
face of the join. -/
theorem sameFace_dartI_of_path (S : RotationSystem L) (n : ℕ) : ∀ (d : K.Dart) (hd : d.fst ≠ z)
    (hd' : ((R.facePerm ^ n) d).fst ≠ z), (∀ k ≤ n, ((R.facePerm ^ k) d).fst ≠ z) →
      (h.rotationSystem R S).SameFace (h.dartI d hd) (h.dartI ((R.facePerm ^ n) d) hd') := by
  induction n with
  | zero => exact fun d hd hd' _ => SameCycle.refl _ _
  | succ n ih =>
    intro d hd hd' hk
    have h1 := hk 1 (by omega)
    rw [pow_one, R.fst_facePerm] at h1
    refine SameCycle.trans (y := (h.rotationSystem R S).facePerm (h.dartI d hd))
      (sameCycle_apply_right.2 (SameCycle.refl _ _)) ?_
    rw [h.facePerm_dartI R S d hd h1]
    have h2 := ih (R.facePerm d) (by rwa [R.fst_facePerm]) (by
      rwa [← Equiv.Perm.mul_apply, ← pow_succ]) fun k hkn => by
        rw [← Equiv.Perm.mul_apply, ← pow_succ]
        exact hk _ (by omega)
    simp only [← Equiv.Perm.mul_apply, ← pow_succ] at h2
    exact h2

/-- The boundary of a face of `K` at `z`, without the vertex `z`, is a part of the boundary of a
face of the join. -/
theorem sameFace_dartI_around [Finite V] (hR : R.FacesAreCycles) (S : RotationSystem L) {x x' : V}
    (hx : K.Adj z x) (hx' : K.Adj z x') (hxx' : R.facePerm (dartTo hx) = (dartTo hx').symm) :
    (h.rotationSystem R S).SameFace (h.dartI (R.next (dartTo hx')) (fst_next_dartTo R _))
      (h.dartI (dartTo hx) hx.ne') := by
  classical
  let e := (dartTo hx').symm
  have he : ∃ n, 0 < n ∧ (R.facePerm ^ n) e = e :=
    ⟨orderOf R.facePerm, orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩
  obtain ⟨hN, hNe⟩ := Nat.find_spec he
  have hmin := fun m (hm : m < Nat.find he) => Nat.find_min he hm
  generalize Nat.find he = N at hN hNe hmin
  have h1 : R.facePerm e = R.next (dartTo hx') := rfl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    refine ⟨N - 2, ?_⟩
    have : N ≠ 1 := by
      rintro rfl
      rw [pow_one, h1] at hNe
      exact fst_next_dartTo R hx' (congrArg (fun d => d.fst) hNe)
    omega
  have h2 : (R.facePerm ^ n) (R.next (dartTo hx')) = dartTo hx := by
    refine R.facePerm.injective ?_
    rw [hxx', ← h1, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
    exact hNe
  have h3 := h.sameFace_dartI_of_path (R := R) S n (R.next (dartTo hx')) (fst_next_dartTo R _)
    (by rw [h2]; exact hx.ne') fun k hk h4 => by
      rw [← h1, ← Equiv.Perm.mul_apply, ← pow_succ] at h4
      refine hmin (k + 1) (by omega) ⟨by omega, ?_⟩
      exact (hR.1 e _ (sameCycle_pow_right.2 (SameCycle.refl _ _)) h4.symm).symm
  simpa only [h2] using h3

/-- The boundary of the join passes from the dart `x → z` through the face of `L` at `z'` to the
dart that follows `z → x'` in `K`, where `x'` follows `x` at `z`. -/
theorem ReversesOrder.sameFace_dartTo_next [Finite W] {h : IsVertexJoin K z L z' p q D i j}
    (hr : h.ReversesOrder R S) (hS : S.FacesAreCycles) {x x' : V} (hx : K.Adj z x)
    (hx' : K.Adj z x') (hxx' : R.facePerm (dartTo hx) = (dartTo hx').symm) :
    (h.rotationSystem R S).SameFace (h.dartI (dartTo hx) hx.ne')
      (h.dartJ (dartTo (h.map_p x' hx').1) (h.map_p x' hx').1.ne') ∧
    (h.rotationSystem R S).SameFace (h.dartI (dartTo hx) hx.ne')
      (h.dartI (R.next (dartTo hx')) (fst_next_dartTo R _)) := by
  have h1 := h.symm.sameFace_dartI_around hS R (h.map_p x' hx').1 (h.map_p x hx).1
    (hr.facePerm_dartTo hx hx' hxx')
  rw [h.rotationSystem_symm] at h1
  have h2 : (h.rotationSystem R S).SameFace (h.dartI (dartTo hx) hx.ne')
      (h.dartJ (dartTo (h.map_p x' hx').1) (h.map_p x' hx').1.ne') := by
    refine SameCycle.trans ?_ h1
    have h3 := h.facePerm_dartTo R S hx
    have h4 : (h.rotationSystem R S).SameFace (h.dartI (dartTo hx) hx.ne')
      ((h.rotationSystem R S).facePerm (h.dartI (dartTo hx) hx.ne')) :=
      sameCycle_apply_right.2 (SameCycle.refl _ _)
    rw [h3] at h4
    exact h4
  refine ⟨h2, h2.trans ?_⟩
  have h3 := h.symm.facePerm_dartTo S R (h.map_p x' hx').1
  rw [h.rotationSystem_symm] at h3
  have h4 : (h.rotationSystem R S).SameFace
      (h.dartJ (dartTo (h.map_p x' hx').1) (h.map_p x' hx').1.ne')
      ((h.rotationSystem R S).facePerm
        (h.dartJ (dartTo (h.map_p x' hx').1) (h.map_p x' hx').1.ne')) :=
    sameCycle_apply_right.2 (SameCycle.refl _ _)
  have h5 : (h.rotationSystem R S).facePerm
      (h.dartJ (dartTo (h.map_p x' hx').1) (h.map_p x' hx').1.ne') = _ := h3
  rw [h5] at h4
  have h6 : ∀ (x'' : V) (hx'' : K.Adj z x''), x'' = x' →
      h.symm.dartJ (R.next (dartTo hx'')) (fst_next_dartTo R _) =
        h.dartI (R.next (dartTo hx')) (fst_next_dartTo R _) := by
    rintro _ _ rfl
    rfl
  rw [h6 _ _ (h.map_p x' hx').2] at h4
  exact h4

theorem ReversesOrder.sameFace_dartI_pow [Finite W] {h : IsVertexJoin K z L z' p q D i j}
    (hr : h.ReversesOrder R S) (hS : S.FacesAreCycles) (n : ℕ) : ∀ (d : K.Dart) (hd : d.fst ≠ z)
    (hd' : ((R.facePerm ^ n) d).fst ≠ z),
      (h.rotationSystem R S).SameFace (h.dartI d hd) (h.dartI ((R.facePerm ^ n) d) hd') := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hd hd'
    obtain _ | n := n
    · exact SameCycle.refl _ _
    by_cases h1 : d.snd = z
    · -- the boundary leaves the copy of `K - z` and comes back
      obtain ⟨x, hx, rfl⟩ := eq_dartTo h1
      obtain ⟨x', hx', hxx'⟩ := exists_facePerm_dartTo R hx
      obtain _ | n := n
      · rw [zero_add, pow_one, hxx'] at hd'
        exact absurd rfl hd'
      refine (hr.sameFace_dartTo_next hS hx hx' hxx').2.trans ?_
      have h2 : (R.facePerm ^ (n + 1 + 1)) (dartTo hx) =
          (R.facePerm ^ n) (R.next (dartTo hx')) := by
        rw [pow_succ, Equiv.Perm.mul_apply, hxx', pow_succ, Equiv.Perm.mul_apply]
        rfl
      have h3 := ih n (by omega) (R.next (dartTo hx')) (fst_next_dartTo R _) (h2 ▸ hd')
      simp only [← h2] at h3
      exact h3
    · refine SameCycle.trans (y := (h.rotationSystem R S).facePerm (h.dartI d hd))
        (sameCycle_apply_right.2 (SameCycle.refl _ _)) ?_
      rw [h.facePerm_dartI R S d hd h1]
      have h2 := ih n (by omega) (R.facePerm d) (by rwa [R.fst_facePerm]) (by
        rwa [← Equiv.Perm.mul_apply, ← pow_succ])
      simp only [← Equiv.Perm.mul_apply, ← pow_succ] at h2
      exact h2

/-- The darts of the join on the same face as a dart `d₀` of `K`. -/
theorem ReversesOrder.sameFace_of_sameFace [Finite V] [Finite W]
    {h : IsVertexJoin K z L z' p q D i j} (hr : h.ReversesOrder R S) (hS : S.FacesAreCycles)
    {d₀ : K.Dart} {hd₀ : d₀.fst ≠ z} {g : D.Dart}
    (hg : (h.rotationSystem R S).SameFace (h.dartI d₀ hd₀) g) :
    (∀ d hd, h.dartI d hd = g → R.SameFace d₀ d) ∧
      ∀ e he, h.dartJ e he = g → ∃ x, ∃ hx : K.Adj z x, R.SameFace d₀ (dartTo hx) ∧
        S.SameFace e (dartTo (h.map_p x hx).1).symm := by
  have := h.finite
  revert hg
  refine fun hg => sameCycle_induction (P := fun g => (∀ d hd, h.dartI d hd = g → R.SameFace d₀ d) ∧
      ∀ e he, h.dartJ e he = g → ∃ x, ∃ hx : K.Adj z x, R.SameFace d₀ (dartTo hx) ∧
        S.SameFace e (dartTo (h.map_p x hx).1).symm) (fun g hP => ?_) hg ⟨fun d hd h1 => ?_,
          fun e he h1 => absurd h1.symm (h.dartI_ne_dartJ _ hd₀ _ he)⟩
  swap
  · rw [h.dartI_injective h1]
    exact SameCycle.refl _ _
  rcases h.dart_cases g with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩
  · have h1 := hP.1 d hd rfl
    by_cases h2 : d.snd = z
    · obtain ⟨x, hx, rfl⟩ := eq_dartTo h2
      have h3 := h.facePerm_dartTo R S hx
      refine ⟨fun d' hd' h4 => absurd (h4.trans h3) (h.dartI_ne_dartJ _ _ _ _),
        fun e he h4 => ⟨x, hx, h1, ?_⟩⟩
      rw [h.symm.dartI_injective (h4.trans h3)]
      exact (SameCycle.refl S.facePerm (dartTo (h.map_p x hx).1).symm).apply_left
    · have h3 := h.facePerm_dartI R S d hd h2
      refine ⟨fun d' hd' h4 => ?_,
        fun e he h4 => absurd (h4.trans h3).symm (h.dartI_ne_dartJ _ _ _ _)⟩
      rw [h.dartI_injective (h4.trans h3)]
      exact sameCycle_apply_right.2 h1
  · obtain ⟨x, hx, h1, h2⟩ := hP.2 e he rfl
    by_cases h3 : e.snd = z'
    · -- the boundary comes back from `L` to `K`
      obtain ⟨x', hx', h4⟩ := exists_facePerm_dartTo R hx
      have h5 := hr.facePerm_dartTo hx hx' h4
      have h6 : S.facePerm e = S.facePerm (dartTo (h.map_p x' hx').1) := by
        rw [h5]
        exact hS.1 _ _ (sameCycle_apply_left.2 h2) ((S.fst_facePerm e).trans h3)
      obtain rfl := S.facePerm.injective h6
      have h7 := h.symm.facePerm_dartTo S R (h.map_p x' hx').1
      rw [h.rotationSystem_symm] at h7
      have h8 : ∀ (x'' : V) (hx'' : K.Adj z x''), x'' = x' →
          h.symm.dartJ (R.next (dartTo hx'')) (fst_next_dartTo R _) =
            h.dartI (R.next (dartTo hx')) (fst_next_dartTo R _) := by
        rintro _ _ rfl
        rfl
      rw [h8 _ _ (h.map_p x' hx').2] at h7
      refine ⟨fun d' hd' h9 => ?_,
        fun e he h9 => absurd (h9.trans h7).symm (h.dartI_ne_dartJ _ _ _ _)⟩
      rw [h.dartI_injective (h9.trans h7)]
      have h10 : R.SameFace d₀ (dartTo hx').symm := h4 ▸ SameCycle.apply_right h1
      exact SameCycle.apply_right h10
    · have h4 := h.symm.facePerm_dartI S R e he h3
      rw [h.rotationSystem_symm] at h4
      refine ⟨fun d' hd' h5 => absurd (h5.trans h4) (h.dartI_ne_dartJ _ _ _ _),
        fun e' he' h5 => ⟨x, hx, h1, ?_⟩⟩
      rw [h.symm.dartI_injective (h5.trans h4)]
      exact sameCycle_apply_left.2 h2

/-- **The faces of the join on the side of `K`.** Two darts of `K` that do not start at `z` belong
to the same face of the join if and only if they belong to the same face of `K`. -/
theorem ReversesOrder.sameFace_dartI_iff [Finite V] [Finite W]
    {h : IsVertexJoin K z L z' p q D i j} (hr : h.ReversesOrder R S) (hS : S.FacesAreCycles)
    {d d' : K.Dart} (hd : d.fst ≠ z) (hd' : d'.fst ≠ z) :
    (h.rotationSystem R S).SameFace (h.dartI d hd) (h.dartI d' hd') ↔ R.SameFace d d' := by
  refine ⟨fun h1 => (hr.sameFace_of_sameFace hS h1).1 d' hd' rfl, fun h1 => ?_⟩
  obtain ⟨n, rfl⟩ := h1.exists_nat_pow_eq
  exact hr.sameFace_dartI_pow hS n d hd hd'

/-- **The faces of the join on the side of `L`.** -/
theorem ReversesOrder.sameFace_dartJ_iff [Finite V] [Finite W]
    {h : IsVertexJoin K z L z' p q D i j} (hr : h.ReversesOrder R S) (hR : R.FacesAreCycles)
    {e e' : L.Dart} (he : e.fst ≠ z') (he' : e'.fst ≠ z') :
    (h.rotationSystem R S).SameFace (h.dartJ e he) (h.dartJ e' he') ↔ S.SameFace e e' := by
  rw [← h.rotationSystem_symm]
  exact hr.symm.sameFace_dartI_iff hR he he'

/-- **The merged faces.** A dart `d` of `K` and a dart `e` of `L` belong to the same face of the
join if and only if there is a neighbour `x` of `z` such that `d` belongs to the face of `x → z` and
`e` belongs to the face of `z' → p x`. -/
theorem ReversesOrder.sameFace_dartI_dartJ_iff [Finite V] [Finite W]
    {h : IsVertexJoin K z L z' p q D i j} (hr : h.ReversesOrder R S) (hS : S.FacesAreCycles)
    (hR : R.FacesAreCycles) {d : K.Dart} {e : L.Dart} (hd : d.fst ≠ z) (he : e.fst ≠ z') :
    (h.rotationSystem R S).SameFace (h.dartI d hd) (h.dartJ e he) ↔
      ∃ x, ∃ hx : K.Adj z x, R.SameFace d (dartTo hx) ∧
        S.SameFace e (dartTo (h.map_p x hx).1).symm := by
  refine ⟨fun h1 => (hr.sameFace_of_sameFace hS h1).2 e he rfl, ?_⟩
  rintro ⟨x, hx, h1, h2⟩
  obtain ⟨x', hx', h3⟩ := exists_facePerm_dartTo R hx
  refine ((hr.sameFace_dartI_iff hS hd hx.ne').2 h1).trans ?_
  refine (hr.sameFace_dartTo_next hS hx hx' h3).1.trans ?_
  refine (hr.sameFace_dartJ_iff hR _ he).2 (SameCycle.trans ?_ h2.symm)
  rw [← hr.facePerm_dartTo hx hx' h3]
  exact sameCycle_apply_right.2 (SameCycle.refl _ _)

end Faces

end IsVertexJoin

end TopComb.GrunbaumColoring
