module

public import TopComb.Cohomology.BorelNumerable
public import TopComb.Cech.FinitisticCover

/-!
# Layers of invariant partitions of unity

Let `(t_j)` be a partition of unity of a `G`-space `X` by invariant functions, and for each `j` let
there be a `G`-map from an invariant set containing the support of `t_j` to one of the `G`-spaces
`Y_l`. For `n ∈ ℕ` and a label `l` the points at which exactly `n` functions are positive, one of
which has the label `l`, lie in an open invariant set `W n l` with a `G`-map to `Y_l`
(`TopComb.exists_orbitLayers`). This is the usual argument that a partition of unity of finite order
gives a finite cover; compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
III.(3.15), Exercise 2, and the proof of I.(6.13).

* `TopComb.exists_orbitLayers`: the sets `W n l`;
* `TopComb.exists_finite_orbitCover`: the finite cover for a partition of unity of finite order and
  finitely many labels.
-/

@[expose] public section

noncomputable section

open Set MulAction TopComb.Cech

namespace TopComb

variable {G X J L : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {Y : L → Type} [∀ l, TopologicalSpace (Y l)] [∀ l, MulAction G (Y l)]

/-- The set of points at which the functions with index in `T` are positive and larger than the
other functions is invariant, if the functions are invariant. -/
def orbitLayer (t : PartitionOfUnity J X) (ht : ∀ j (g : G) (x : X), t j (g • x) = t j x)
    (T : Finset J) : SubMulAction G X where
  carrier := ostrandSet t T
  smul_mem' g x hx i hi := by simpa only [ht] using hx i hi

/-- **Layers of an invariant partition of unity.** Let `t` be a partition of unity of `X` by
invariant functions, let the support of `t j` lie in the invariant set `U j`, and let `U j` have a
`G`-map to `Y (ℓ j)`. Then there are open invariant sets `W n l` with `G`-maps `W n l → Y l` such
that a point at which exactly `n` functions are positive lies in some `W n l`. -/
theorem exists_orbitLayers (t : PartitionOfUnity J X)
    (ht : ∀ j (g : G) (x : X), t j (g • x) = t j x) (U : J → SubMulAction G X)
    (hU : ∀ j x, 0 < t j x → x ∈ U j) (ℓ : J → L)
    (hf : ∀ j, Nonempty (EquivariantMap G (U j) (Y (ℓ j)))) :
    ∃ W : ℕ → L → SubMulAction G X, (∀ n l, IsOpen (W n l : Set X)) ∧
      (∀ n l, Nonempty (EquivariantMap G (W n l) (Y l))) ∧
      ∀ x, ∃ l, x ∈ W (posFinset t x).card l := by
  classical
  let I := {T : Finset J // T.Nonempty}
  let pick (T : I) : J := T.2.choose
  have hle (T : I) : orbitLayer t ht T.1 ≤ U (pick T) := fun x hx ↦
    hU _ x (hx _ T.2.choose_spec).1
  have key (n : ℕ) (l : L) : ∃ W : SubMulAction G X, IsOpen (W : Set X) ∧
      Nonempty (EquivariantMap G W (Y l)) ∧
      ∀ T : {T : I // T.1.card = n ∧ ℓ (pick T) = l}, orbitLayer t ht T.1.1 ≤ W := by
    refine OrbitCover.merge (fun T : {T : I // T.1.card = n ∧ ℓ (pick T) = l} ↦
      orbitLayer t ht T.1.1) (fun T ↦ isOpen_ostrandSet t _) (fun T R hn ↦ ?_) fun T ↦ ?_
    · exact disjoint_ostrandSet t (fun he ↦ hn (Subtype.ext (Subtype.ext he)))
        (T.2.1.trans R.2.1.symm)
    · obtain ⟨T, -, rfl⟩ := T
      exact ⟨(hf _).some.comp (subMulActionInclOfLE (hle T))⟩
  choose W ho hg hsub using key
  refine ⟨W, ho, hg, fun x ↦ ?_⟩
  let T : I := ⟨posFinset t x, posFinset_nonempty t x⟩
  exact ⟨ℓ (pick T), hsub _ _ ⟨T, rfl, rfl⟩ (show x ∈ orbitLayer t ht T.1 from
    mem_ostrandSet_posFinset t x)⟩

/-- **Finite covers from partitions of unity of finite order.** Let `t` be a partition of unity of
`X` by invariant functions, at most `d` of which are positive at each point, let the support of
`t j` lie in the invariant set `U j`, and let `U j` have a `G`-map to `Y (ℓ j)`, where `ℓ j` is one
of finitely many labels. Then `X` is covered by finitely many open invariant sets with `G`-maps to
the spaces `Y l`. -/
theorem exists_finite_orbitCover [Finite L] (t : PartitionOfUnity J X)
    (ht : ∀ j (g : G) (x : X), t j (g • x) = t j x) {d : ℕ} (hd : ∀ x, (posFinset t x).card ≤ d)
    (U : J → SubMulAction G X) (hU : ∀ j x, 0 < t j x → x ∈ U j) (ℓ : J → L)
    (hf : ∀ j, Nonempty (EquivariantMap G (U j) (Y (ℓ j)))) :
    ∃ (r : ℕ) (W : Fin r → SubMulAction G X) (l : Fin r → L), (∀ i, IsOpen (W i : Set X)) ∧
      (∀ x, ∃ i, x ∈ W i) ∧ ∀ i, Nonempty (EquivariantMap G (W i) (Y (l i))) := by
  obtain ⟨W, ho, hg, hc⟩ := exists_orbitLayers t ht U hU ℓ hf
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin (d + 1) × L)
  refine ⟨r, fun i ↦ W (e.symm i).1 (e.symm i).2, fun i ↦ (e.symm i).2, fun i ↦ ho _ _,
    fun x ↦ ?_, fun i ↦ hg _ _⟩
  obtain ⟨l, hl⟩ := hc x
  exact ⟨e (⟨_, Nat.lt_succ_of_le (hd x)⟩, l), by simpa using hl⟩

end TopComb
