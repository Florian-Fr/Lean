module

public import TopComb.GCW.WhiteheadSets
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The join of two G-spaces in coordinates

A point of the join `X * Y` (tom Dieck, *Transformation Groups*, II §10, p. 169) has a parameter
`t` in the unit interval, a point of `X` when `t > 0`, and a point of `Y` when `t < 1`. The
topology is the coarsest one for which these partially defined coordinates are continuous. This
description also covers empty factors, with `X * ∅ = X`, and the join is associative and
commutative up to equivariant homeomorphism. The comparison with the quotient topology is in
`TopComb.EquivariantHomotopy.HomotopyRep.JoinQuotient`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb

/-- The join of two spaces in coordinates. The first factor sits at `wt = 1`, the second at
`wt = 0`. -/
structure PairJoin (X Y : Type*) where
  wt : I
  fst : 0 < wt → X
  snd : wt < 1 → Y

namespace PairJoin

variable {G X Y Z X' Y' W : Type*}

theorem ext {p q : PairJoin X Y} (hw : p.wt = q.wt) (hf : ∀ h h', p.fst h = q.fst h')
    (hs : ∀ h h', p.snd h = q.snd h') : p = q := by
  cases p
  cases q
  cases hw
  congr 1
  · exact funext fun h => hf h h
  · exact funext fun h => hs h h

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace X']
  [TopologicalSpace Y'] [TopologicalSpace W]

instance : TopologicalSpace (PairJoin X Y) :=
  TopologicalSpace.generateFrom ({s | ∃ U : Set I, IsOpen U ∧ s = {p | p.wt ∈ U}} ∪
    {s | ∃ V : Set X, IsOpen V ∧ s = {p | ∃ h : 0 < p.wt, p.fst h ∈ V}} ∪
    {s | ∃ V : Set Y, IsOpen V ∧ s = {p | ∃ h : p.wt < 1, p.snd h ∈ V}})

@[fun_prop]
theorem continuous_wt : Continuous (wt : PairJoin X Y → I) :=
  continuous_def.mpr fun U hU =>
    TopologicalSpace.isOpen_generateFrom_of_mem (.inl (.inl ⟨U, hU, rfl⟩))

theorem isOpen_fst {V : Set X} (hV : IsOpen V) :
    IsOpen {p : PairJoin X Y | ∃ h : 0 < p.wt, p.fst h ∈ V} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (.inl (.inr ⟨V, hV, rfl⟩))

theorem isOpen_snd {V : Set Y} (hV : IsOpen V) :
    IsOpen {p : PairJoin X Y | ∃ h : p.wt < 1, p.snd h ∈ V} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (.inr ⟨V, hV, rfl⟩)

theorem continuous_fst : Continuous fun p : {p : PairJoin X Y // 0 < p.wt} => p.1.fst p.2 := by
  refine continuous_def.mpr fun V hV => ?_
  convert (isOpen_fst (Y := Y) hV).preimage continuous_subtype_val using 1
  ext p
  exact ⟨fun h => ⟨p.2, h⟩, fun ⟨_, h⟩ => h⟩

theorem continuous_snd : Continuous fun p : {p : PairJoin X Y // p.wt < 1} => p.1.snd p.2 := by
  refine continuous_def.mpr fun V hV => ?_
  convert (isOpen_snd (X := X) hV).preimage continuous_subtype_val using 1
  ext p
  exact ⟨fun h => ⟨p.2, h⟩, fun ⟨_, h⟩ => h⟩

theorem wt_comp {f : W → PairJoin X Y} (hf : Continuous f) : Continuous fun w => (f w).wt :=
  continuous_wt.comp hf

theorem fst_comp {f : W → PairJoin X Y} (hf : Continuous f) (h : ∀ w, 0 < (f w).wt) :
    Continuous fun w => (f w).fst (h w) :=
  continuous_fst.comp (hf.subtype_mk h)

theorem snd_comp {f : W → PairJoin X Y} (hf : Continuous f) (h : ∀ w, (f w).wt < 1) :
    Continuous fun w => (f w).snd (h w) :=
  continuous_snd.comp (hf.subtype_mk h)

/-- Continuity into the join is tested on the three coordinates. -/
theorem continuous_of {f : W → PairJoin X Y} (hw : Continuous fun w => (f w).wt)
    (hf : Continuous fun w : {w // 0 < (f w).wt} => (f w.1).fst w.2)
    (hs : Continuous fun w : {w // (f w).wt < 1} => (f w.1).snd w.2) : Continuous f := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ((⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact hU.preimage hw
  · have ho : IsOpen {w : W | 0 < (f w).wt} := isOpen_lt continuous_const hw
    convert ho.isOpenMap_subtype_val _ (hV.preimage hf) using 1
    ext x
    exact ⟨fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩, by rintro ⟨⟨_, h⟩, hx, rfl⟩; exact ⟨h, hx⟩⟩
  · have ho : IsOpen {w : W | (f w).wt < 1} := isOpen_lt hw continuous_const
    convert ho.isOpenMap_subtype_val _ (hV.preimage hs) using 1
    ext x
    exact ⟨fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩, by rintro ⟨⟨_, h⟩, hx, rfl⟩; exact ⟨h, hx⟩⟩

/-- The class of a triple with both coordinates given. -/
def mk' (x : X) (y : Y) (t : I) : PairJoin X Y := ⟨t, fun _ => x, fun _ => y⟩

@[fun_prop]
theorem continuous_mk' : Continuous fun p : X × Y × I => mk' p.1 p.2.1 p.2.2 :=
  continuous_of (by simp only [mk']; fun_prop) (by simp only [mk']; fun_prop)
    (by simp only [mk']; fun_prop)

instance [T2Space X] [T2Space Y] : T2Space (PairJoin X Y) := by
  refine ⟨fun p q hpq => ?_⟩
  by_cases hw : p.wt = q.wt
  · by_cases hf : ∃ h h', p.fst h ≠ q.fst h'
    · obtain ⟨h, h', hn⟩ := hf
      obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := t2_separation hn
      refine ⟨_, _, isOpen_fst hU, isOpen_fst hV, ⟨h, hp⟩, ⟨h', hq⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro r ⟨_, h1⟩ ⟨_, h2⟩
      exact Set.disjoint_left.mp hd h1 h2
    · by_cases hs : ∃ h h', p.snd h ≠ q.snd h'
      · obtain ⟨h, h', hn⟩ := hs
        obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := t2_separation hn
        refine ⟨_, _, isOpen_snd hU, isOpen_snd hV, ⟨h, hp⟩, ⟨h', hq⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro r ⟨_, h1⟩ ⟨_, h2⟩
        exact Set.disjoint_left.mp hd h1 h2
      · push Not at hf hs
        exact absurd (ext hw hf hs) hpq
  · obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := t2_separation hw
    exact ⟨_, _, hU.preimage continuous_wt, hV.preimage continuous_wt, hp, hq,
      hd.preimage _⟩

/-! ### Functoriality -/

/-- The map of joins induced by maps of the factors. -/
def map (f : C(X, X')) (g : C(Y, Y')) : C(PairJoin X Y, PairJoin X' Y') where
  toFun p := ⟨p.wt, fun h => f (p.fst h), fun h => g (p.snd h)⟩
  continuous_toFun := continuous_of continuous_wt (f.continuous.comp continuous_fst)
    (g.continuous.comp continuous_snd)

@[simp] theorem map_wt (f : C(X, X')) (g : C(Y, Y')) (p : PairJoin X Y) :
    (map f g p).wt = p.wt := rfl

@[simp] theorem map_fst (f : C(X, X')) (g : C(Y, Y')) (p : PairJoin X Y) (h) :
    (map f g p).fst h = f (p.fst h) := rfl

@[simp] theorem map_snd (f : C(X, X')) (g : C(Y, Y')) (p : PairJoin X Y) (h) :
    (map f g p).snd h = g (p.snd h) := rfl

@[simp] theorem map_id : map (ContinuousMap.id X) (ContinuousMap.id Y) = ContinuousMap.id _ := rfl

theorem map_comp {X'' Y'' : Type*} [TopologicalSpace X''] [TopologicalSpace Y'']
    (f : C(X, X')) (g : C(Y, Y')) (f' : C(X', X'')) (g' : C(Y', Y'')) :
    map (f'.comp f) (g'.comp g) = (map f' g').comp (map f g) := rfl

/-- Homotopies of the two factors induce a homotopy of the join. -/
def mapHomotopy (F : C(I × X, X')) (K : C(I × Y, Y')) :
    C(I × PairJoin X Y, PairJoin X' Y') where
  toFun p := ⟨p.2.wt, fun h => F (p.1, p.2.fst h), fun h => K (p.1, p.2.snd h)⟩
  continuous_toFun := by
    have hc {P : I × PairJoin X Y → Prop} : Continuous fun p : {p // P p} => p.1.2 :=
      _root_.continuous_snd.comp continuous_subtype_val
    have hr {P : I × PairJoin X Y → Prop} : Continuous fun p : {p // P p} => p.1.1 :=
      _root_.continuous_fst.comp continuous_subtype_val
    have hw : Continuous fun p : I × PairJoin X Y => p.2.wt := by fun_prop
    exact continuous_of hw
      (F.continuous.comp (hr.prodMk (fst_comp hc fun p => p.2)))
      (K.continuous.comp (hr.prodMk (snd_comp hc fun p => p.2)))

/-- Homotopic maps of the factors induce homotopic maps of the join. -/
theorem map_homotopic {f f' : C(X, X')} {g g' : C(Y, Y')} (hf : f.Homotopic f')
    (hg : g.Homotopic g') : (map f g).Homotopic (map f' g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨K⟩ := hg
  refine ⟨⟨mapHomotopy F.toContinuousMap K.toContinuousMap, fun p => ?_, fun p => ?_⟩⟩
  · exact ext rfl (fun h _ => F.apply_zero _) fun h _ => K.apply_zero _
  · exact ext rfl (fun h _ => F.apply_one _) fun h _ => K.apply_one _

/-- The join of two homotopy equivalences. -/
def homotopyEquiv (e : ContinuousMap.HomotopyEquiv X X') (f : ContinuousMap.HomotopyEquiv Y Y') :
    ContinuousMap.HomotopyEquiv (PairJoin X Y) (PairJoin X' Y') where
  toFun := map e.toFun f.toFun
  invFun := map e.invFun f.invFun
  left_inv := map_homotopic e.left_inv f.left_inv
  right_inv := map_homotopic e.right_inv f.right_inv

/-- The join of two homeomorphisms. -/
def congr (e : X ≃ₜ X') (f : Y ≃ₜ Y') : PairJoin X Y ≃ₜ PairJoin X' Y' where
  toFun := map ⟨e, e.continuous⟩ ⟨f, f.continuous⟩
  invFun := map ⟨e.symm, e.symm.continuous⟩ ⟨f.symm, f.symm.continuous⟩
  left_inv _ := ext rfl (fun _ _ => e.symm_apply_apply _) fun _ _ => f.symm_apply_apply _
  right_inv _ := ext rfl (fun _ _ => e.apply_symm_apply _) fun _ _ => f.apply_symm_apply _
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-! ### Symmetry and empty factors -/

theorem symm_pos {t : I} (h : 0 < σ t) : t < 1 := by
  rwa [← unitInterval.symm_one, unitInterval.symm_lt_symm] at h

theorem symm_lt_one {t : I} (h : σ t < 1) : 0 < t := by
  rwa [← unitInterval.symm_zero, unitInterval.symm_lt_symm] at h

theorem continuous_swapFun : Continuous fun p : PairJoin X Y =>
    (⟨σ p.wt, fun h => p.snd (symm_pos h), fun h => p.fst (symm_lt_one h)⟩ : PairJoin Y X) :=
  continuous_of (unitInterval.continuous_symm.comp continuous_wt)
    (snd_comp continuous_subtype_val fun p => symm_pos p.2)
    (fst_comp continuous_subtype_val fun p => symm_lt_one p.2)

variable (X Y) in
/-- The join is commutative. -/
def comm : PairJoin X Y ≃ₜ PairJoin Y X where
  toFun p := ⟨σ p.wt, fun h => p.snd (symm_pos h), fun h => p.fst (symm_lt_one h)⟩
  invFun p := ⟨σ p.wt, fun h => p.snd (symm_pos h), fun h => p.fst (symm_lt_one h)⟩
  left_inv _ := ext (unitInterval.symm_symm _) (fun _ _ => rfl) fun _ _ => rfl
  right_inv _ := ext (unitInterval.symm_symm _) (fun _ _ => rfl) fun _ _ => rfl
  continuous_toFun := continuous_swapFun
  continuous_invFun := continuous_swapFun

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem wt_eq_one [IsEmpty Y] (p : PairJoin X Y) : p.wt = 1 := by
  by_contra h
  exact isEmptyElim (p.snd (lt_of_le_of_ne unitInterval.le_one' h))

variable (X Y) in
/-- The join with the empty space is the other factor. -/
def emptyRight [IsEmpty Y] : PairJoin X Y ≃ₜ X where
  toFun p := p.fst (p.wt_eq_one ▸ zero_lt_one)
  invFun x := ⟨1, fun _ => x, fun h => (lt_irrefl _ h).elim⟩
  left_inv p := ext p.wt_eq_one.symm (fun _ _ => rfl) fun h _ => (lt_irrefl _ h).elim
  right_inv _ := rfl
  continuous_toFun := fst_comp continuous_id fun p => p.wt_eq_one ▸ zero_lt_one
  continuous_invFun := continuous_of continuous_const continuous_subtype_val
    (continuous_iff_continuousAt.mpr fun w => (lt_irrefl _ w.2).elim)

end Topology

theorem nonempty_iff : Nonempty (PairJoin X Y) ↔ Nonempty X ∨ Nonempty Y := by
  constructor
  · rintro ⟨p⟩
    by_cases h : 0 < p.wt
    · exact .inl ⟨p.fst h⟩
    · exact .inr ⟨p.snd ((not_lt.mp h).trans_lt zero_lt_one)⟩
  · rintro (⟨⟨x⟩⟩ | ⟨⟨y⟩⟩)
    · exact ⟨⟨1, fun _ => x, fun h => (lt_irrefl _ h).elim⟩⟩
    · exact ⟨⟨0, fun h => (lt_irrefl _ h).elim, fun _ => y⟩⟩

/-! ### Group actions -/

section Action

variable [Group G] [MulAction G X] [MulAction G Y]

instance : MulAction G (PairJoin X Y) where
  smul g p := ⟨p.wt, fun h => g • p.fst h, fun h => g • p.snd h⟩
  one_smul p := ext rfl (fun h _ => one_smul G (p.fst h)) fun h _ => one_smul G (p.snd h)
  mul_smul g g' p := ext rfl (fun h _ => mul_smul g g' (p.fst h))
    fun h _ => mul_smul g g' (p.snd h)

@[simp] theorem smul_wt (g : G) (p : PairJoin X Y) : (g • p).wt = p.wt := rfl

@[simp] theorem smul_fst (g : G) (p : PairJoin X Y) (h) : (g • p).fst h = g • p.fst h := rfl

@[simp] theorem smul_snd (g : G) (p : PairJoin X Y) (h) : (g • p).snd h = g • p.snd h := rfl

theorem smul_eq_iff {g : G} {p : PairJoin X Y} :
    g • p = p ↔ (∀ h, g • p.fst h = p.fst h) ∧ ∀ h, g • p.snd h = p.snd h := by
  constructor
  · intro hp
    have key : ∀ q : PairJoin X Y, q = p →
        (∀ h h', q.fst h = p.fst h') ∧ ∀ h h', q.snd h = p.snd h' := by
      rintro q rfl
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact ⟨fun h => (key _ hp).1 h h, fun h => (key _ hp).2 h h⟩
  · exact fun h => ext rfl (fun h' _ => h.1 h') fun h' _ => h.2 h'

instance [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul G X]
    [ContinuousSMul G Y] : ContinuousSMul G (PairJoin X Y) where
  continuous_smul := by
    have hc {P : G × PairJoin X Y → Prop} : Continuous fun p : {p // P p} => p.1.2 :=
      _root_.continuous_snd.comp continuous_subtype_val
    have hr {P : G × PairJoin X Y → Prop} : Continuous fun p : {p // P p} => p.1.1 :=
      _root_.continuous_fst.comp continuous_subtype_val
    have hw : Continuous fun p : G × PairJoin X Y => p.2.wt := by fun_prop
    exact continuous_of hw (hr.smul (fst_comp hc fun p => p.2))
      (hr.smul (snd_comp hc fun p => p.2))

/-- The isotropy group at a point with `0 < t < 1` (p. 169). -/
theorem stabilizer_inner (p : PairJoin X Y) (h : 0 < p.wt) (h' : p.wt < 1) :
    stabilizer G p = stabilizer G (p.fst h) ⊓ stabilizer G (p.snd h') := by
  ext g
  exact smul_eq_iff.trans ⟨fun hg => ⟨hg.1 h, hg.2 h'⟩, fun hg => ⟨fun _ => hg.1, fun _ => hg.2⟩⟩

/-- The isotropy group at a point of the first factor. -/
theorem stabilizer_one (p : PairJoin X Y) (h : 0 < p.wt) (h' : ¬ p.wt < 1) :
    stabilizer G p = stabilizer G (p.fst h) := by
  ext g
  exact smul_eq_iff.trans ⟨fun hg => hg.1 h, fun hg => ⟨fun _ => hg, fun h => (h' h).elim⟩⟩

/-- The isotropy group at a point of the second factor. -/
theorem stabilizer_zero (p : PairJoin X Y) (h : ¬ 0 < p.wt) (h' : p.wt < 1) :
    stabilizer G p = stabilizer G (p.snd h') := by
  ext g
  exact smul_eq_iff.trans ⟨fun hg => hg.2 h', fun hg => ⟨fun h' => (h h').elim, fun _ => hg⟩⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The identity `(X * Y)^H = X^H * Y^H` (p. 169), as a homeomorphism. -/
def fixed (H : Subgroup G) :
    fixedPoints H (PairJoin X Y) ≃ₜ PairJoin (fixedPoints H X) (fixedPoints H Y) where
  toFun p := ⟨p.1.wt, fun h => ⟨p.1.fst h, fun k => (smul_eq_iff.mp (p.2 k)).1 h⟩,
    fun h => ⟨p.1.snd h, fun k => (smul_eq_iff.mp (p.2 k)).2 h⟩⟩
  invFun p := ⟨⟨p.wt, fun h => (p.fst h).1, fun h => (p.snd h).1⟩, fun k =>
    smul_eq_iff.mpr ⟨fun h => (p.fst h).2 k, fun h => (p.snd h).2 k⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hc {P : fixedPoints H (PairJoin X Y) → Prop} :
        Continuous fun p : {p // P p} => p.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have hw : Continuous fun p : fixedPoints H (PairJoin X Y) => p.1.wt := by fun_prop
    exact continuous_of hw
      ((fst_comp hc fun p => p.2).subtype_mk _) ((snd_comp hc fun p => p.2).subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_of (f := fun p : PairJoin (fixedPoints H X)
        (fixedPoints H Y) =>
      ⟨p.wt, fun h => (p.fst h).1, fun h => (p.snd h).1⟩) continuous_wt ?_ ?_) _
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd

end Action

end PairJoin

end TopComb
