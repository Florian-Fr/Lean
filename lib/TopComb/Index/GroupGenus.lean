module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.ContinuousMap.Basic
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

@[expose] public section

/-!
# The genus of a group action

An open slice (`GroupGenus.IsOpenSlice G V`) is an open set `V` such that `x ∈ V` and `g • x ∈ V`
imply `g = 1`. `GroupGenus.GenusLE G X n` means that `X` is covered by the translates of `n` open
slices. The extended-natural
value `GroupGenus.genus G X` is the least such `n`, or `∞` if no finite family exists.
The empty space has genus zero, and an action which is not free (`IsFreeAction`) has infinite
genus.

Continuous equivariant maps pull back open slices, so genus is monotone under these maps and
invariant under equivariant homeomorphisms; Blagojević–Karasev state this monotonicity after
their Lemma 2.3 and attribute it to Schwarz. These definitions and elementary properties apply to
arbitrary groups; finiteness of the group is unnecessary here.

For continuous actions of finite groups, this is the open-slice form of Definition 2.1 in
Blagojević–Karasev, arXiv:1211.5003. Their invariant open sets carry equivariant maps to the
discrete group; the fibers over the identity are the slices. The genus originates in
A. S. Schwarz, *The genus of a fiber space*, Amer. Math. Soc. Transl. (2) 55 (1966). The
definition as printed, with invariant open sets and equivariant maps to `G`, is
`genusLE_iff_exists_invariant_cover` in `TopComb.Index.GroupGenusOne`.
-/

noncomputable section

open Set Topology

namespace TopComb.GroupGenus

variable (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X]

/-- An open slice: an open set `V` such that `x ∈ V` and `g • x ∈ V` imply `g = 1`. It contains
at most one point of each orbit, and no nonidentity group element carries a point of `V` back
into `V`. (This is not Bredon's slice at a point, Definition II.4.1, which is relative to the
stabilizer; for a free action of a finite discrete group the two notions agree.) -/
def IsOpenSlice {X : Type*} [TopologicalSpace X] [MulAction G X] (V : Set X) : Prop :=
  IsOpen V ∧ ∀ (g : G) (x : X), x ∈ V → g • x ∈ V → g = 1

/-- The translates of `n` open slices cover `X`. This is the open-slice form of Definition 2.1
of arXiv:1211.5003, with `n` counting the slices. -/
def GenusLE (n : ℕ) : Prop :=
  ∃ V : Fin n → Set X, (∀ i, IsOpenSlice G (V i)) ∧ ∀ x, ∃ i, ∃ g : G, g • x ∈ V i

/-- The genus of the action: the least number of open orbit slices, or `∞` if no finite
family of slices covers `X` by its translates. -/
def genus : ℕ∞ := ⨅ (n : ℕ) (_ : GenusLE G X n), (n : ℕ∞)

variable {G X}

/-- An upper bound for genus remains valid after increasing the number of slices. -/
theorem GenusLE.mono {m n : ℕ} (h : GenusLE G X m) (hmn : m ≤ n) : GenusLE G X n := by
  obtain ⟨V, hs, hc⟩ := h
  refine ⟨fun i => if hi : i.val < m then V ⟨i.val, hi⟩ else ∅, fun i => ⟨?_, fun g x => ?_⟩,
    fun x => ?_⟩
  · dsimp only
    split_ifs
    exacts [(hs _).1, isOpen_empty]
  · dsimp only
    split_ifs
    exacts [(hs _).2 g x, fun hx => hx.elim]
  · obtain ⟨i, g, hi⟩ := hc x
    exact ⟨⟨i.val, i.isLt.trans_le hmn⟩, g, by simpa using hi⟩

/-- A family of zero slices covers exactly the empty space. -/
theorem genusLE_zero_iff : GenusLE G X 0 ↔ IsEmpty X :=
  ⟨fun ⟨_, _, hc⟩ => ⟨fun x => (hc x).elim fun i => i.elim0⟩,
    fun _ => ⟨Fin.elim0, fun i => i.elim0, fun x => isEmptyElim x⟩⟩

/-- The numerical upper bound is equivalent to the existence of the indicated open slices. -/
theorem genus_le_iff {n : ℕ} : genus G X ≤ n ↔ GenusLE G X n := by
  constructor
  · intro h
    by_contra hn
    have hlt : ∀ m, GenusLE G X m → n < m := fun m hm => by
      by_contra hle
      exact hn (hm.mono (not_lt.mp hle))
    have : (n : ℕ∞) < genus G X :=
      lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))
        (le_iInf₂ fun m hm => ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (hlt m hm)))
    exact this.not_ge h
  · exact fun h => iInf₂_le n h

/-- Genus is infinite exactly when no finite family of open slices suffices. -/
theorem genus_eq_top_iff : genus G X = ⊤ ↔ ∀ n, ¬ GenusLE G X n := by
  refine ⟨fun h n hn => ?_, fun h => ?_⟩
  · have hle := genus_le_iff.mpr hn
    rw [h] at hle
    exact ENat.natCast_ne_top n (top_le_iff.mp hle)
  · exact iInf₂_eq_top.mpr fun n hn => (h n hn).elim

/-- Genus is finite exactly when some finite family of open slices suffices. -/
theorem genus_lt_top_iff : genus G X < ⊤ ↔ ∃ n, GenusLE G X n := by
  classical
  constructor
  · intro h
    by_contra hn
    have htop : genus G X = ⊤ := genus_eq_top_iff.mpr fun n hn' => hn ⟨n, hn'⟩
    exact h.ne htop
  · rintro ⟨n, hn⟩
    exact lt_of_le_of_lt (genus_le_iff.mpr hn) (ENat.natCast_lt_top n)

/-- The empty space is the only space of genus zero. -/
theorem genus_eq_zero_iff : genus G X = 0 ↔ IsEmpty X := by
  rw [← genusLE_zero_iff (G := G), ← genus_le_iff, Nat.cast_zero, nonpos_iff_eq_zero]

/-- Every nonempty space has genus at least one, including actions of the trivial group. -/
theorem one_le_genus_iff : 1 ≤ genus G X ↔ Nonempty X := by
  rw [Order.one_le_iff_ne_zero, ne_eq, genus_eq_zero_iff, not_isEmpty_iff]

/-- A trivial group needs only one open slice: the whole space. -/
theorem genusLE_one_of_subsingleton [Subsingleton G] : GenusLE G X 1 :=
  ⟨fun _ => univ, fun _ => ⟨isOpen_univ, fun g _ _ _ => Subsingleton.elim g 1⟩,
    fun _ => ⟨0, 1, mem_univ _⟩⟩

/-- Every nonempty space with an action of a trivial group has genus one. -/
theorem genus_eq_one_of_subsingleton [Subsingleton G] [Nonempty X] : genus G X = 1 :=
  le_antisymm (genus_le_iff.mpr genusLE_one_of_subsingleton)
    (one_le_genus_iff.mpr inferInstance)

/-- Finite genus forces a free action: a stabilizer element can be conjugated to a
stabilizer element at a point of an open slice. This is the freeness implicit in the genus
of Definition 2.1 of arXiv:1211.5003. -/
theorem GenusLE.eq_one_of_smul_eq {n : ℕ} (h : GenusLE G X n) :
    ∀ (g : G) (x : X), g • x = x → g = 1 := by
  obtain ⟨V, hs, hc⟩ := h
  intro g x hg
  obtain ⟨i, a, hx⟩ := hc x
  have hconj : a * g * a⁻¹ = 1 :=
    (hs i).2 (a * g * a⁻¹) (a • x) hx (by simpa [mul_smul, hg] using hx)
  simpa [mul_assoc] using congrArg (fun b : G => a⁻¹ * b * a) hconj

/-- Finite genus forces a free action, in the form of PaperLib's `IsFreeAction`. -/
theorem GenusLE.isFreeAction {n : ℕ} (h : GenusLE G X n) : IsFreeAction G X :=
  fun g x hg => h.eq_one_of_smul_eq g x hg

/-- An action which is not free has infinite genus. -/
theorem genus_eq_top_of_not_free (h : ¬ IsFreeAction G X) : genus G X = ⊤ := by
  apply genus_eq_top_iff.mpr
  intro n hn
  exact h hn.isFreeAction

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- An open slice pulls back to an open slice along a continuous equivariant map. -/
theorem IsOpenSlice.preimage {V : Set Y} (hV : IsOpenSlice G V) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) : IsOpenSlice G (f ⁻¹' V) :=
  ⟨hV.1.preimage f.continuous, fun g x hx hgx =>
    hV.2 g (f x) hx (by simpa only [mem_preimage, hf] using hgx)⟩

/-- Pulling back open slices along a continuous equivariant map gives a genus bound for
the source. This is the monotonicity of Schwarz's genus, stated by Blagojević–Karasev
(arXiv:1211.5003) after their Lemma 2.3 and attributed there to Schwarz. -/
theorem GenusLE.pullback {n : ℕ} (h : GenusLE G Y n) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) : GenusLE G X n := by
  obtain ⟨V, hs, hc⟩ := h
  refine ⟨fun i => f ⁻¹' V i, fun i => (hs i).preimage f hf, fun x => ?_⟩
  · obtain ⟨i, g, hi⟩ := hc (f x)
    exact ⟨i, g, by simpa only [mem_preimage, hf] using hi⟩

/-- Genus is monotone under continuous equivariant maps (Schwarz; stated after Lemma 2.3 of
arXiv:1211.5003). -/
theorem genus_mono (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) : genus G X ≤ genus G Y := by
  exact le_iInf₂ fun n hn => genus_le_iff.mpr (hn.pullback f hf)

/-- Equivariant homeomorphisms preserve genus. -/
theorem genus_eq_of_homeomorph_of_smul (e : X ≃ₜ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) : genus G X = genus G Y := by
  refine le_antisymm (genus_mono ⟨e, e.continuous⟩ he)
    (genus_mono ⟨e.symm, e.symm.continuous⟩ ?_)
  intro g y
  apply e.injective
  change e (e.symm (g • y)) = e (g • e.symm y)
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

end TopComb.GroupGenus
