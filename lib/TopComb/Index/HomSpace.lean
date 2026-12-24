module

public import TopComb.Index.HomComplexConn

@[expose] public section

/-!
# The space of a Hom complex, with the action of an involution of the first graph

For relations `r` on `V` and `s` on a finite set `W`, `HomComplex.HomSp r s` is the realization of
the Hom complex `Hom(r, s)`: the families `(x_v)_{v ∈ V}` of probability vectors on `W` such that
the supports of `x_a` and `x_b` are completely joined by `s` whenever `r a b`. The relations need
not be symmetric or loopless, so graphs with loops are included; for simple graphs `H` and `G` it is
the space `homSet H G` of `TopComb.Index.HomComplex` (`homSet_eq_homRelSet`).

* `HomSp.map`, `HomSp.comap`: the maps induced by a relation homomorphism in the second and in the
  first argument.
* `HomSp.homotopic_of_joined`: two maps into `HomSp r s` are homotopic along segments if at each
  point the unions of the two supports are completely joined.
* `RelInvolution r`, `RelInvolution.FlipsEdge`: an involution `γ` of `r`, and the condition that
  `v` and `γ v` are related for some `v`.
* `HomInv γ s`: the space `HomSp r s` with the action of `ℤ/2` through `(γ x)_v = x_{γ v}`. The
  action is free if `γ` flips an edge and `s` has no loops (`HomInv.isCancelSMul`).
* `HomK.toHomInv`, `HomK.ofHomInv`, `HomK.ht_homInv`: `HomK m G` is `HomInv γ G` for the exchange
  `γ` of the vertices `0` and `1` of `K_{m+2}`.
* `HomInv.ht_top_completeGraph`: for every involution of `K_{m+2}` that flips an edge,
  `ht Hom(K_{m+2}, K_{m+d+2}) = d`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 9.23, p. 140;
  Propositions 18.5, 18.10 and 18.12, pp. 316–318;
  Theorem 19.10, p. 331.
-/

noncomputable section

open Finset

namespace TopComb.HomComplex

/-- The adjacency relation of a simple graph has no loops. -/
instance adj_irrefl {W : Type*} (G : SimpleGraph W) : Std.Irrefl G.Adj := G.loopless

/-! ### The space of a Hom complex for relations -/

section Space

variable {V V' W W' : Type} [Fintype W] [Fintype W']

/-- The realization of the Hom complex `Hom(r, s)` of two relations: the families of probability
vectors on `W`, indexed by `V`, whose supports at related elements of `V` are completely joined
by `s`. -/
def homRelSet (r : V → V → Prop) (s : W → W → Prop) : Set (V → W → ℝ) :=
  {x | (∀ v w, 0 ≤ x v w) ∧ (∀ v, ∑ w, x v w = 1) ∧
    ∀ a b, r a b → ∀ u w, x a u ≠ 0 → x b w ≠ 0 → s u w}

/-- For simple graphs, `homRelSet` is the set `homSet` of `TopComb.Index.HomComplex`. -/
theorem homSet_eq_homRelSet (H : SimpleGraph V) (G : SimpleGraph W) :
    homSet H G = homRelSet H.Adj G.Adj := rfl

/-- The Hom complex `Hom(r, s)` of two relations as a topological space. -/
def HomSp (r : V → V → Prop) (s : W → W → Prop) : Type := homRelSet r s

namespace HomSp

variable {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop} {s' : W' → W' → Prop}

instance : TopologicalSpace (HomSp r s) := inferInstanceAs (TopologicalSpace (homRelSet r s))

instance : T2Space (HomSp r s) := inferInstanceAs (T2Space (homRelSet r s))

/-- The probability vectors of a point of `Hom(r, s)`. -/
def pt (x : HomSp r s) : V → W → ℝ := (x : homRelSet r s).val

/-- The point of `Hom(r, s)` with given probability vectors. -/
def mk (x : V → W → ℝ) (hx : x ∈ homRelSet r s) : HomSp r s := (⟨x, hx⟩ : homRelSet r s)

/-- The probability vectors of the point built from `x` are `x`. -/
@[simp] theorem pt_mk (x : V → W → ℝ) (hx : x ∈ homRelSet r s) : (mk x hx).pt = x := rfl

/-- The probability vectors of a point satisfy the conditions of `homRelSet`. -/
theorem pt_mem (x : HomSp r s) : x.pt ∈ homRelSet r s := (x : homRelSet r s).property

/-- Two points of `Hom(r, s)` with the same probability vectors are equal. -/
theorem ext {x y : HomSp r s} (h : x.pt = y.pt) : x = y :=
  Subtype.ext (p := (· ∈ homRelSet r s)) h

/-- The probability vectors depend continuously on the point. -/
theorem continuous_pt : Continuous (pt (r := r) (s := s)) :=
  continuous_subtype_val (p := (· ∈ homRelSet r s))

/-- The probability vector of each `v` depends continuously on the point. -/
theorem continuous_pt_apply (v : V) : Continuous fun x : HomSp r s => x.pt v :=
  (continuous_apply v).comp continuous_pt

/-- A map to `Hom(r, s)` is continuous if its probability vectors are. -/
theorem continuous_of_continuous_pt {X : Type*} [TopologicalSpace X] {f : X → HomSp r s}
    (hf : Continuous fun z => (f z).pt) : Continuous f :=
  hf.subtype_mk (p := (· ∈ homRelSet r s)) _ |>.congr fun _ => rfl

/-- The entries of the probability vectors are nonnegative. -/
theorem pt_nonneg (x : HomSp r s) (v : V) (w : W) : 0 ≤ x.pt v w := x.pt_mem.1 v w

/-- The entries of each probability vector sum to `1`. -/
theorem sum_pt (x : HomSp r s) (v : V) : ∑ w, x.pt v w = 1 := x.pt_mem.2.1 v

/-- The supports of the vectors of related elements are completely joined by `s`. -/
theorem rel (x : HomSp r s) {a b : V} (h : r a b) {u w : W} (hu : x.pt a u ≠ 0)
    (hw : x.pt b w ≠ 0) : s u w :=
  x.pt_mem.2.2 a b h u w hu hw

/-- Each probability vector has nonempty support. -/
theorem exists_pt_ne_zero (x : HomSp r s) (v : V) : ∃ w, x.pt v w ≠ 0 := by
  by_contra! h
  have := x.sum_pt v
  simp [h] at this

/-- If `s` has no loops, the vectors of two related elements have disjoint supports. -/
theorem pt_eq_zero_of_ne_zero [Std.Irrefl s] (x : HomSp r s) {a b : V} (h : r a b) {u : W}
    (hu : x.pt a u ≠ 0) : x.pt b u = 0 := by
  by_contra hb
  exact irrefl u (x.rel h hu hb)

/-- A point of `Hom(r, s)` gives a homomorphism `r → s`: choose an element in the support of each
vector. -/
theorem exists_relHom (x : HomSp r s) : Nonempty (r →r s) := by
  choose c hc using x.exists_pt_ne_zero
  exact ⟨⟨c, fun {a b} h => x.rel h (hc a) (hc b)⟩⟩

/-- `Hom(r, s)` is nonempty if and only if there is a homomorphism `r → s`. -/
theorem nonempty_iff : Nonempty (HomSp r s) ↔ Nonempty (r →r s) := by
  classical
  refine ⟨fun ⟨x⟩ => x.exists_relHom, fun ⟨f⟩ => ⟨mk (fun v => Pi.single (f v) 1) ⟨?_, ?_, ?_⟩⟩⟩
  · intro v w
    by_cases h : w = f v
    · subst h; simp
    · simp [h]
  · intro v
    simp
  · intro a b h u w hu hw
    have hu' : u = f a := by by_contra hne; simp [hne] at hu
    have hw' : w = f b := by by_contra hne; simp [hne] at hw
    rw [hu', hw']
    exact f.map_rel h

/-- The map `Hom(r', s) → Hom(r, s)` induced by a homomorphism `r → r'`: restriction of the
coordinates. -/
def comap (f : r →r r') : C(HomSp r' s, HomSp r s) where
  toFun x := mk (fun v => x.pt (f v))
    ⟨fun _ _ => x.pt_nonneg _ _, fun _ => x.sum_pt _, fun _ _ h _ _ hu hw =>
      x.rel (f.map_rel h) hu hw⟩
  continuous_toFun := continuous_of_continuous_pt <| continuous_pi fun v =>
    continuous_pt_apply (f v)

/-- The probability vectors of `comap f x`. -/
@[simp] theorem pt_comap (f : r →r r') (x : HomSp r' s) (v : V) :
    (comap f x).pt v = x.pt (f v) := rfl

/-- The map `Hom(r, s) → Hom(r, s')` induced by a homomorphism `s → s'`: push the probability
vectors forward. -/
def map [DecidableEq W'] (f : s →r s') : C(HomSp r s, HomSp r s') where
  toFun x := mk (fun v => HomK.push f (x.pt v)) <| by
    refine ⟨fun v w' => sum_nonneg fun w _ => x.pt_nonneg v w, fun v => ?_, ?_⟩
    · simp only [HomK.push]
      rw [Finset.sum_fiberwise univ f (x.pt v)]
      exact x.sum_pt v
    · intro a b hab u' w' hu hw
      obtain ⟨u, hu1, hu2⟩ := exists_ne_zero_of_sum_ne_zero hu
      obtain ⟨w, hw1, hw2⟩ := exists_ne_zero_of_sum_ne_zero hw
      rw [mem_filter] at hu1 hw1
      rw [← hu1.2, ← hw1.2]
      exact f.map_rel (x.rel hab hu2 hw2)
  continuous_toFun := continuous_of_continuous_pt <| continuous_pi fun v => continuous_pi fun _ =>
    continuous_finsetSum _ fun w _ => (continuous_apply w).comp (continuous_pt_apply v)

/-- The probability vectors of `map f x`. -/
@[simp] theorem pt_map [DecidableEq W'] (f : s →r s') (x : HomSp r s) (v : V) :
    (map f x).pt v = HomK.push f (x.pt v) := rfl

/-- **Homotopies along segments.** Let `f` and `g` be maps to `Hom(r, s)`. If for every point `x`
and all related `a`, `b` the union of the supports of `f(x)_a` and `g(x)_a` is completely joined to
the union of the supports of `f(x)_b` and `g(x)_b`, then `f` and `g` are homotopic. -/
theorem homotopic_of_joined {X : Type*} [TopologicalSpace X] (f g : C(X, HomSp r s))
    (h : ∀ x a b, r a b → ∀ u w, ((f x).pt a u ≠ 0 ∨ (g x).pt a u ≠ 0) →
      ((f x).pt b w ≠ 0 ∨ (g x).pt b w ≠ 0) → s u w) : f.Homotopic g := by
  have hsupp (t : unitInterval) (x : X) (v : V) (w : W)
      (hw : (1 - (t : ℝ)) * (f x).pt v w + t * (g x).pt v w ≠ 0) :
      (f x).pt v w ≠ 0 ∨ (g x).pt v w ≠ 0 := by
    by_contra! hc
    exact hw (by simp [hc.1, hc.2])
  refine ⟨⟨⟨fun z => mk (fun v w => (1 - (z.1 : ℝ)) * (f z.2).pt v w + z.1 * (g z.2).pt v w)
    ⟨fun v w => ?_, fun v => ?_, fun a b hab u w hu hw => ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.2.2) (pt_nonneg _ _ _))
      (mul_nonneg z.1.2.1 (pt_nonneg _ _ _))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_pt, sum_pt]
    ring
  · exact h _ _ _ hab _ _ (hsupp _ _ _ _ hu) (hsupp _ _ _ _ hw)
  · refine continuous_of_continuous_pt (continuous_pi fun v => continuous_pi fun w => ?_)
    have ht : Continuous fun z : unitInterval × X => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hf : Continuous fun z : unitInterval × X => (f z.2).pt v w :=
      (continuous_apply w).comp ((continuous_pt_apply v).comp (f.continuous.comp continuous_snd))
    have hg : Continuous fun z : unitInterval × X => (g z.2).pt v w :=
      (continuous_apply w).comp ((continuous_pt_apply v).comp (g.continuous.comp continuous_snd))
    exact ((continuous_const.sub ht).mul hf).add (ht.mul hg)
  · exact ext (by funext v w; simp)
  · exact ext (by funext v w; simp)

end HomSp

end Space

/-! ### Involutions of the first graph -/

section Involution

variable {V V' W W' : Type} [Fintype W] [Fintype W']

/-- An involution of a relation `r` on `V`: a map `V → V` that preserves `r` and is its own
inverse. -/
structure RelInvolution (r : V → V → Prop) extends r →r r where
  /-- Applying the map twice gives the identity. -/
  involutive : Function.Involutive toFun

namespace RelInvolution

variable {r : V → V → Prop}

instance : CoeFun (RelInvolution r) fun _ => V → V := ⟨fun γ => γ.toRelHom⟩

/-- Applying an involution twice gives the identity. -/
theorem apply_apply (γ : RelInvolution r) (v : V) : γ (γ v) = v := γ.involutive v

/-- An involution of `r` preserves `r`. -/
theorem map_rel (γ : RelInvolution r) {a b : V} (h : r a b) : r (γ a) (γ b) := γ.toRelHom.map_rel h

/-- The involution `γ` flips an edge: some `v` is related to `γ v`. -/
class FlipsEdge (γ : RelInvolution r) : Prop where
  /-- There is an element related to its image. -/
  exists_rel : ∃ v, r v (γ v)

end RelInvolution

variable {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop} {s' : W' → W' → Prop}

/-- The space `Hom(r, s)` with the action of `ℤ/2` induced by an involution `γ` of `r`: the element
`-1` sends `(x_v)` to `(x_{γ v})`. -/
def HomInv (_γ : RelInvolution r) (s : W → W → Prop) : Type := HomSp r s

namespace HomInv

variable (γ : RelInvolution r) (γ' : RelInvolution r')

instance : TopologicalSpace (HomInv γ s) := inferInstanceAs (TopologicalSpace (HomSp r s))

instance : T2Space (HomInv γ s) := inferInstanceAs (T2Space (HomSp r s))

/-- The space `Hom(r, s)` without its action. -/
def toHomSp : HomInv γ s ≃ₜ HomSp r s := Homeomorph.refl _

/-- The probability vectors of a point. -/
def pt {γ : RelInvolution r} (x : HomInv γ s) : V → W → ℝ := (toHomSp γ x).pt

/-- Two points with the same probability vectors are equal. -/
theorem ext {γ : RelInvolution r} {x y : HomInv γ s} (h : x.pt = y.pt) : x = y := HomSp.ext h

/-- The probability vectors depend continuously on the point. -/
theorem continuous_pt : Continuous (pt (γ := γ) (s := s)) := HomSp.continuous_pt

/-- The involution of `Hom(r, s)` induced by `γ`. -/
def flip (x : HomInv γ s) : HomInv γ s := HomSp.comap γ.toRelHom (toHomSp γ x)

/-- The map `flip γ` is its own inverse. -/
theorem flip_involutive : Function.Involutive (flip (s := s) γ) := fun x =>
  ext <| funext fun v => congrArg (pt x) (γ.apply_apply v)

instance : MulAction ℤˣ (HomInv γ s) := Z2.ofInvolution (flip γ) (flip_involutive γ)

variable {γ}

/-- The element `-1` acts by `flip γ`. -/
theorem neg_one_smul (x : HomInv γ s) : (-1 : ℤˣ) • x = flip γ x :=
  Z2.ofInvolution_neg_one_smul (flip_involutive γ) x

/-- The probability vectors of `-x`: `(-x)_v = x_{γ v}`. -/
@[simp] theorem pt_neg_one_smul (x : HomInv γ s) (v : V) : ((-1 : ℤˣ) • x).pt v = x.pt (γ v) := by
  rw [neg_one_smul]
  rfl

instance : ContinuousConstSMul ℤˣ (HomInv γ s) :=
  Z2.continuousConstSMul_ofInvolution (flip_involutive γ) (HomSp.comap γ.toRelHom).continuous

/-- **The action is free** if `γ` flips an edge and `s` has no loops: the vectors of `v` and `γ v`
have disjoint nonempty supports (Kozlov, *Combinatorial Algebraic Topology*, Proposition 18.12). -/
theorem neg_one_smul_ne [γ.FlipsEdge] [Std.Irrefl s] (x : HomInv γ s) : (-1 : ℤˣ) • x ≠ x := by
  intro h
  obtain ⟨v, hv⟩ := RelInvolution.FlipsEdge.exists_rel (γ := γ)
  obtain ⟨u, hu⟩ := HomSp.exists_pt_ne_zero (toHomSp γ x) v
  have h1 : x.pt (γ v) u = x.pt v u := by rw [← pt_neg_one_smul, h]
  exact hu (h1.symm.trans (HomSp.pt_eq_zero_of_ne_zero (toHomSp γ x) hv hu))

/-- The free action of `neg_one_smul_ne`, as an instance. -/
instance isCancelSMul [γ.FlipsEdge] [Std.Irrefl s] : IsCancelSMul ℤˣ (HomInv γ s) :=
  Z2.isCancelSMul_of_ne neg_one_smul_ne

/-- A continuous map that commutes with the involutions, as an equivariant map. -/
def equivariantMap {X Y : Type*} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace Y]
    [MulAction ℤˣ Y] (f : C(X, Y)) (hf : ∀ x, f ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • f x) :
    EquivariantMap ℤˣ X Y where
  toFun := f
  continuous_toFun := f.continuous
  map_smul' g x := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp only [one_smul]
    · exact hf x

/-- **Functoriality in the second argument**: a homomorphism `s → s'` induces an equivariant map
`Hom(r, s) → Hom(r, s')`. -/
def mapEquivariant [DecidableEq W'] (f : s →r s') :
    EquivariantMap ℤˣ (HomInv γ s) (HomInv γ s') :=
  equivariantMap (X := HomInv γ s) (Y := HomInv γ s') (HomSp.map (r := r) f) fun x => by
    rw [neg_one_smul, neg_one_smul]
    rfl

variable {γ'} in
/-- **Functoriality in the first argument**: a homomorphism `f : r → r'` that commutes with the
involutions induces an equivariant map `Hom(r', s) → Hom(r, s)`. -/
def comapEquivariant (f : r →r r') (hf : ∀ v, f (γ v) = γ' (f v)) :
    EquivariantMap ℤˣ (HomInv γ' s) (HomInv γ s) :=
  equivariantMap (X := HomInv γ' s) (Y := HomInv γ s) (HomSp.comap (s := s) f) fun x => by
    rw [neg_one_smul, neg_one_smul]
    exact HomSp.ext (funext fun v => congrArg x.pt (hf v).symm)

/-- `ht Hom(r, s) ≤ ht Hom(r, s')` for a homomorphism `s → s'`. -/
theorem ht_le_of_relHom [γ.FlipsEdge] [Std.Irrefl s] [Std.Irrefl s'] (f : s →r s') :
    Z2.ht (HomInv γ s) ≤ Z2.ht (HomInv γ s') := by
  classical
  exact Z2.ht_le_of_equivariantMap (mapEquivariant f)

variable {γ'} in
/-- `ht Hom(r', s) ≤ ht Hom(r, s)` for an equivariant homomorphism `r → r'`: the height reverses the
order in the first argument. -/
theorem ht_le_of_relHom_left [γ.FlipsEdge] [γ'.FlipsEdge] [Std.Irrefl s] (f : r →r r')
    (hf : ∀ v, f (γ v) = γ' (f v)) : Z2.ht (HomInv γ' s) ≤ Z2.ht (HomInv γ s) :=
  Z2.ht_le_of_equivariantMap (comapEquivariant f hf)

variable {γ'} in
/-- The image of a flipped edge under an equivariant homomorphism is a flipped edge. -/
theorem _root_.TopComb.HomComplex.RelInvolution.FlipsEdge.of_relHom [γ.FlipsEdge] (f : r →r r')
    (hf : ∀ v, f (γ v) = γ' (f v)) : γ'.FlipsEdge := by
  obtain ⟨v, hv⟩ := RelInvolution.FlipsEdge.exists_rel (γ := γ)
  exact ⟨f v, hf v ▸ f.map_rel hv⟩

end HomInv

end Involution

/-! ### Complete graphs -/

section Complete

open Examples

variable {W : Type} [Fintype W]

/-- The exchange of the vertices `0` and `1` of `K_{m+2}`. -/
def swapInvolution (m : ℕ) : RelInvolution (⊤ : SimpleGraph (Fin (m + 2))).Adj where
  toFun := Equiv.swap 0 1
  map_rel' h := (HomK.swap01 m).map_adj_iff.mpr h
  involutive := Equiv.swap_apply_self 0 1

/-- The values of `swapInvolution m`. -/
@[simp] theorem swapInvolution_apply (m : ℕ) (i : Fin (m + 2)) :
    swapInvolution m i = Equiv.swap 0 1 i := rfl

instance (m : ℕ) : (swapInvolution m).FlipsEdge := ⟨0, by simp⟩

namespace HomK

variable {m : ℕ} {G : SimpleGraph W}

/-- `HomK m G` is the space `Hom(K_{m+2}, G)` with the action of the exchange of `0` and `1`. -/
def toHomInv (m : ℕ) (G : SimpleGraph W) :
    EquivariantMap ℤˣ (HomK m G) (HomInv (swapInvolution m) G.Adj) :=
  HomInv.equivariantMap (X := HomK m G) (Y := HomInv (swapInvolution m) G.Adj)
    ⟨fun x => x, continuous_id⟩ fun x => by
      rw [HomInv.neg_one_smul]
      exact neg_one_smul x

/-- The inverse of `HomK.toHomInv`. -/
def ofHomInv (m : ℕ) (G : SimpleGraph W) :
    EquivariantMap ℤˣ (HomInv (swapInvolution m) G.Adj) (HomK m G) :=
  HomInv.equivariantMap (X := HomInv (swapInvolution m) G.Adj) (Y := HomK m G)
    ⟨fun x => x, continuous_id⟩ fun x => by
      rw [HomInv.neg_one_smul]
      exact (neg_one_smul (m := m) (G := G) x).symm

/-- `ofHomInv` is a left inverse of `toHomInv`. -/
@[simp] theorem ofHomInv_toHomInv (x : HomK m G) : ofHomInv m G (toHomInv m G x) = x := rfl

/-- `ofHomInv` is a right inverse of `toHomInv`. -/
@[simp] theorem toHomInv_ofHomInv (x : HomInv (swapInvolution m) G.Adj) :
    toHomInv m G (ofHomInv m G x) = x := rfl

/-- The two descriptions of `Hom(K_{m+2}, G)` have the same height. -/
theorem ht_homInv (m : ℕ) (G : SimpleGraph W) :
    Z2.ht (HomInv (swapInvolution m) G.Adj) = Z2.ht (HomK m G) :=
  le_antisymm (Z2.ht_le_of_equivariantMap (ofHomInv m G))
    (Z2.ht_le_of_equivariantMap (toHomInv m G))

end HomK

namespace HomInv

variable {m : ℕ} (γ : RelInvolution (⊤ : SimpleGraph (Fin (m + 2))).Adj)

/-- **`ind Hom(K_{m+2}, K_{m+d+2}) ≤ d`** for every involution `γ` of `K_{m+2}` that flips an edge
`{v, γ v}`: the moment map of `x_v - x_{γ v}` is an odd map to `ℝ^{d+1} ∖ 0`, since this vector sums
to zero and vanishes on a colour of each of the other `m` vertices. -/
theorem indexLE_top_completeGraph [γ.FlipsEdge] (d : ℕ) :
    Z2.IndexLE (HomInv γ (SimpleGraph.completeGraph (Fin (m + d + 2))).Adj) d := by
  obtain ⟨v, hv⟩ := RelInvolution.FlipsEdge.exists_rel (γ := γ)
  let X := HomInv γ (SimpleGraph.completeGraph (Fin (m + d + 2))).Adj
  let δ (x : X) (w : Fin (m + d + 2)) : ℝ := x.pt v w - x.pt (γ v) w
  have hδ0 (x : X) : δ x ≠ 0 := by
    obtain ⟨u, hu⟩ := HomSp.exists_pt_ne_zero (toHomSp γ x) v
    have h1 : x.pt (γ v) u = 0 := HomSp.pt_eq_zero_of_ne_zero (toHomSp γ x) hv hu
    intro h
    have := congrFun h u
    simp only [δ, h1, sub_zero, Pi.zero_apply] at this
    exact hu this
  have hsum (x : X) : ∑ w, δ x w = 0 := by
    have h (i) : ∑ w, x.pt i w = 1 := HomSp.sum_pt (toHomSp γ x) i
    simp [δ, sum_sub_distrib, h]
  have hcard (x : X) : (supp (δ x)).card ≤ d + 2 := by
    choose c hc using HomSp.exists_pt_ne_zero (toHomSp γ x)
    have hinj : Function.Injective c := by
      intro i j hij
      by_contra hne
      have hne' : (⊤ : SimpleGraph (Fin (m + 2))).Adj i j := hne
      exact (HomSp.rel (toHomSp γ x) hne' (hc i) (hij ▸ hc j)) rfl
    let S : Finset (Fin (m + 2)) := univ \ {v, γ v}
    have hS : S.card = m := by
      rw [card_univ_sdiff, card_pair hv, Fintype.card_fin]
      omega
    have hsub : supp (δ x) ⊆ univ \ S.image c := by
      intro w hw
      simp only [mem_sdiff, mem_univ, mem_image, true_and, not_exists, not_and]
      rintro i hi rfl
      simp only [S, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hi
      have h0 : x.pt v (c i) = 0 :=
        HomSp.pt_eq_zero_of_ne_zero (toHomSp γ x) (a := i) (b := v) hi.1 (hc i)
      have h1 : x.pt (γ v) (c i) = 0 :=
        HomSp.pt_eq_zero_of_ne_zero (toHomSp γ x) (a := i) (b := γ v) hi.2 (hc i)
      exact mem_supp.1 hw (by simp [δ, h0, h1])
    refine (card_le_card hsub).trans ?_
    rw [card_univ_sdiff, card_image_of_injective _ hinj, hS, Fintype.card_fin]
    omega
  refine Z2.indexLE_of_forall_ne_zero
    (f := fun (x : X) j => Z2.momentMap (m + d + 2) (d + 1) (δ x) j.succ) ?_ ?_ ?_
  · refine continuous_pi fun j => ?_
    have : Continuous δ := continuous_pi fun w =>
      ((continuous_apply w).comp ((continuous_apply v).comp (continuous_pt γ))).sub
        ((continuous_apply w).comp ((continuous_apply (γ v)).comp (continuous_pt γ)))
    exact (continuous_apply _).comp ((Z2.continuous_momentMap _ _).comp this)
  · intro x
    have h : δ ((-1 : ℤˣ) • x) = -δ x := by
      ext w
      simp [δ, γ.apply_apply]
    ext j
    simp [h, Z2.momentMap_neg]
  · intro x h
    refine Z2.momentMap_ne_zero (hδ0 x) (hcard x) (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => congrFun h j) j
    simp [Z2.momentMap, hsum]

/-- **`Hom(K_{m+2}, K_{m+d+2})` is `(d - 1)`-connected** (`HomK.connGE_complete`), whatever the
involution. -/
theorem connGE_top_completeGraph (d : ℕ) :
    ConnGE (HomInv γ (SimpleGraph.completeGraph (Fin (m + d + 2))).Adj) ((d : ℤ) - 1) :=
  HomK.connGE_complete m d

/-- **`ht Hom(K_{m+2}, K_{m+d+2}) = d`** for every involution of `K_{m+2}` that flips an edge
(Kozlov, *Combinatorial Algebraic Topology*, Theorem 19.10 with Definition 19.3). -/
theorem ht_top_completeGraph [γ.FlipsEdge] (d : ℕ) :
    Z2.ht (HomInv γ (SimpleGraph.completeGraph (Fin (m + d + 2))).Adj) = d :=
  Z2.ht_eq_of_indexLE_of_coindexGE (indexLE_top_completeGraph γ d)
    (connGE_top_completeGraph γ d).coindexGE

end HomInv

end Complete

end TopComb.HomComplex
