import HananiTutteGenusThree.CorollaryRotation

/-!
# The combinatorial orientable genus of `K_k` is `4k`

A rotation system of a graph with `c` connected components has a capped ribbon surface with (at
most) `c` components; making it connected by `c - 1` connected sums (each of which lowers the
Euler characteristic by two) gives a connected closed orientable surface of genus
`(2c - χ) / 2` containing the graph. Accordingly, a graph with `c` components has a rotation
system *of genus at most `g`* if some rotation system has capped Euler characteristic at least
`2c - 2g`; for `c = 1` this is `HasRotationOfGenusLE` (`hasRotationOfGenusLEWith_one`). This is
the combinatorial counterpart of the manuscript's genus of a disconnected graph (least genus of a
connected orientable surface containing it).

For `K_k` (with `c = k`), every rotation system splits into `k` rotation systems of `K`, one per
copy, and `2k - χ = Σᵢ (2 - χᵢ)` (`kkRotation_split`): the genus of a rotation system of `K_k`
is the sum of the genera of its `k` pieces. With the lower bound `gridRotation_eulerChar_le` for
each piece and `k` copies of `kRotation` this gives `KkRotationGenus_eq`: the combinatorial
orientable genus of `K_k` is `4k`.
-/

namespace HananiTutteGenusThree.Corollary

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Upper HananiTutteGenusThree.Ribbon

/-- The graph with darts `D`, reversal `rev`, initial vertices `vertex` and edges `edge`, regarded
as having `c` components, has a rotation system whose capped ribbon surface has Euler
characteristic at least `2c - 2g`, that is, genus at most `g` after connecting its `c` components
by connected sums. -/
def HasRotationOfGenusLEWith (c : ℕ) (D V E : Type) [DecidableEq D] [DecidableEq V]
    [DecidableEq E] (rev : D → D) (vertex : D → V) (edge : D → E) (g : ℕ) : Prop :=
  ∃ (F : Type) (_ : DecidableEq F) (_ : Fintype F) (R : RibbonData D V E F),
    (∀ d, R.rev d = rev d) ∧ (∀ d, R.vertex d = vertex d) ∧ (∀ d, R.edge d = edge d) ∧
      2 * (c : ℤ) - 2 * (g : ℤ) ≤ R.surface.eulerChar

/-- For one component this is `HasRotationOfGenusLE`. -/
theorem hasRotationOfGenusLEWith_one (D V E : Type) [DecidableEq D] [DecidableEq V]
    [DecidableEq E] (rev : D → D) (vertex : D → V) (edge : D → E) (g : ℕ) :
    HasRotationOfGenusLEWith 1 D V E rev vertex edge g ↔
      HasRotationOfGenusLE D V E rev vertex edge g := by
  unfold HasRotationOfGenusLEWith HasRotationOfGenusLE
  norm_num

/-- The combinatorial orientable genus of a graph with `c` components. -/
noncomputable def rotationGenusWith (c : ℕ) (D V E : Type) [DecidableEq D] [DecidableEq V]
    [DecidableEq E] (rev : D → D) (vertex : D → V) (edge : D → E) : ℕ∞ :=
  ⨅ (g : ℕ) (_ : HasRotationOfGenusLEWith c D V E rev vertex edge g), (g : ℕ∞)

/-- The combinatorial orientable genus of `K_k`, a graph with `k` components. -/
noncomputable def KkRotationGenus (k : ℕ) : ℕ∞ :=
  rotationGenusWith k (KkDart k) (KkVertex k) (KkEdge k) kkRev kkTail kkEdge

/-- **Splitting.** Every rotation system of `K_k` consists of `k` rotation systems of `K`, one per
copy, and its capped Euler characteristic is the sum of theirs; equivalently its genus
`(2k - χ)/2` is the sum of their genera `(2 - χᵢ)/2`. -/
theorem kkRotation_split {k : ℕ} {F : Type} [DecidableEq F] [Fintype F]
    (R : RibbonData (KkDart k) (KkVertex k) (KkEdge k) F) (hrev : ∀ d, R.rev d = kkRev d)
    (hvertex : ∀ d, R.vertex d = kkTail d) (hedge : ∀ d, R.edge d = kkEdge d) :
    ∃ (Fi : Fin k → Type) (_ : ∀ i, DecidableEq (Fi i)) (_ : ∀ i, Fintype (Fi i))
      (Ri : ∀ i, GridRotation (Fi i)),
      R.surface.eulerChar = ∑ i, (Ri i).ribbon.surface.eulerChar ∧
      2 * (k : ℤ) - R.surface.eulerChar = ∑ i, (2 - (Ri i).ribbon.surface.eulerChar) := by
  let Ri : ∀ i, GridRotation {f : F // faceLayer R f = i} := fun i =>
    ⟨restrict R rev tail Prod.fst hrev hvertex hedge i, fun _ => rfl,
      restrict_rev R rev tail Prod.fst hrev hvertex hedge i, fun _ => rfl⟩
  have hsum : R.surface.eulerChar = ∑ i, (Ri i).ribbon.surface.eulerChar :=
    eulerChar_eq_sum R rev tail Prod.fst hrev hvertex hedge
  refine ⟨_, inferInstance, inferInstance, Ri, hsum, ?_⟩
  rw [hsum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Every rotation system of `K_k` has capped Euler characteristic at most `-6k`. -/
theorem kkRotation_eulerChar_le {k : ℕ} {F : Type} [DecidableEq F] [Fintype F]
    (R : RibbonData (KkDart k) (KkVertex k) (KkEdge k) F) (hrev : ∀ d, R.rev d = kkRev d)
    (hvertex : ∀ d, R.vertex d = kkTail d) (hedge : ∀ d, R.edge d = kkEdge d) :
    R.surface.eulerChar ≤ -6 * k := by
  obtain ⟨Fi, _, _, Ri, hsum, -⟩ := kkRotation_split R hrev hvertex hedge
  rw [hsum]
  calc ∑ i, (Ri i).ribbon.surface.eulerChar ≤ ∑ _i : Fin k, (-6 : ℤ) :=
        Finset.sum_le_sum fun i _ => gridRotation_eulerChar_le (Ri i)
    _ = -6 * k := by simp; ring

/-- A rotation system of `K_k` of genus at most `g` needs `g ≥ 4k`. -/
theorem kk_rotation_genus_le_imp (k g : ℕ)
    (h : HasRotationOfGenusLEWith k (KkDart k) (KkVertex k) (KkEdge k) kkRev kkTail kkEdge g) :
    4 * k ≤ g := by
  obtain ⟨F, _, _, R, hrev, hvertex, hedge, hχ⟩ := h
  have := kkRotation_eulerChar_le R hrev hvertex hedge
  omega

/-- `k` copies of the explicit rotation system `kRotation` of `K`. -/
noncomputable def kkRotation (k : ℕ) :
    RibbonData (KkDart k) (KkVertex k) (KkEdge k) (Fin k × UCyc starData) :=
  copies (Fin k) kRotation.ribbon

theorem kkRotation_eulerChar (k : ℕ) : (kkRotation k).surface.eulerChar = -6 * k := by
  rw [kkRotation, copies_eulerChar, kRotation_genus_four.1]
  simp only [Fintype.card_fin]
  ring

/-- `K_k` has a rotation system of genus `4k`. -/
theorem kk_hasRotationOfGenusLE (k : ℕ) :
    HasRotationOfGenusLEWith k (KkDart k) (KkVertex k) (KkEdge k) kkRev kkTail kkEdge (4 * k) :=
  ⟨_, inferInstance, inferInstance, kkRotation k,
    fun d => Prod.ext rfl (kRotation.rev_eq d.2),
    fun d => Prod.ext rfl (kRotation.vertex_eq d.2),
    fun d => Prod.ext rfl (kRotation.edge_eq d.2),
    by rw [kkRotation_eulerChar]; push_cast; omega⟩

/-- **The combinatorial orientable genus of `K_k` is `4k`** (for every `k`, including `k = 0`). -/
theorem KkRotationGenus_eq (k : ℕ) : KkRotationGenus k = ((4 * k : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · exact iInf₂_le (4 * k) (kk_hasRotationOfGenusLE k)
  · refine le_iInf₂ fun g hg => ?_
    exact_mod_cast kk_rotation_genus_le_imp k g hg

end HananiTutteGenusThree.Corollary
