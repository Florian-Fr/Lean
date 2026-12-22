module

public import NeuralCodes.CollapseCertificate
public import NeuralCodes.ListModel

/-!
# Certificates for local greatness

For Definition 5.11 and Theorem 5.18, a certificate lists one block of free pairs for each
occurrence of a missing face. Each pair gives the positions of two faces in the list of faces
of the corresponding link. The verifier checks the indices against that list and checks that
there are exactly as many blocks as required.

The cost counts comparisons between faces. It includes testing equality of a candidate face
with a codeword, testing disjointness and containment for links, and the comparisons in
`CollapseCert.verify`. Enumerating sublists and operations on individual labels and indices
are outside this cost measure.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace NeuralCodes.GreatCert

/-- One block of pairs of zero-based indices. -/
abbrev Block := List (ℕ × ℕ)

/-- Each missing face has a block, in the order of `missingFaces`. -/
abbrev Witness := List Block

/-- Check bounds before forming a typed sequence of pairs of indices. -/
def checkBlock (L : List (Finset ℕ)) (b : Block) : Bool × ℕ :=
  if h : ∀ p ∈ b, p.1 < L.length ∧ p.2 < L.length then
    CollapseCert.verify L (b.pmap (fun p hp => (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)) h)
  else (false, 0)

private theorem checkBlock_encode {L : List (Finset ℕ)} (s : CollapseCert.Steps L) :
    checkBlock L (s.map fun p => (p.1.val, p.2.val)) = CollapseCert.verify L s := by
  have hv : ∀ p ∈ (s.map fun p => (p.1.val, p.2.val)), p.1 < L.length ∧ p.2 < L.length := by
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨q.1.isLt, q.2.isLt⟩
  rw [checkBlock, dite_eq_left hv, List.pmap_map]
  congr
  exact (List.pmap_eq_map (f := id) _).trans (List.map_id _)

private theorem checkBlock_sound {K : PreAbstractSimplicialComplex ℕ}
    {L : List (Finset ℕ)} {b : Block} (hL : ∀ σ, σ ∈ K ↔ σ ∈ L) (hb : (checkBlock L b).1 = true) :
    Collapsible K ∧ 2 * b.length + 1 ≤ L.length ∧
      ∀ p ∈ b, p.1 < L.length ∧ p.2 < L.length := by
  unfold checkBlock at hb
  split at hb
  · rename_i hv
    obtain ⟨hc, -, hle⟩ := CollapseCert.verify_sound hL hb
    exact ⟨hc, by simpa only [List.length_pmap] using hle, hv⟩
  · contradiction

private theorem checkBlock_tests_le (L : List (Finset ℕ)) (b : Block) :
    (checkBlock L b).2 ≤ (3 * L.length + 2) * (L.length + 1) := by
  unfold checkBlock
  split
  · exact CollapseCert.verify_tests_le _ _
  · exact Nat.zero_le _

/-- Test a face comparison against each codeword and count the comparisons. -/
def anyWord (p : List ℕ → Bool) : Rows → Bool × ℕ
  | [] => (false, 0)
  | c :: C =>
    let r := anyWord p C
    (p c || r.1, r.2 + 1)

/-- Filter candidates while accumulating the costs of the tests. -/
def selectRows (p : List ℕ → Bool × ℕ) : Rows → Rows × ℕ
  | [] => ([], 0)
  | t :: F =>
    let r := selectRows p F
    let a := p t
    (if a.1 then t :: r.1 else r.1, a.2 + r.2)

/-- Compute the missing faces by comparing each nonempty face with every word. -/
def gaps (C F : Rows) : Rows × ℕ :=
  selectRows (fun t =>
    let r := anyWord (fun c => decide (c.toFinset = t.toFinset)) C
    (!r.1, r.2)) F

/-- For a missing face `s`, test each nonempty face for disjointness from `s` and its
union with `s` for containment in a word. -/
def linkTable (C F : Rows) (s : List ℕ) : Rows × ℕ :=
  selectRows (fun t =>
    let r := anyWord (fun c => decide ((t ++ s).toFinset ⊆ c.toFinset)) C
    (decide (Disjoint t.toFinset s.toFinset) && r.1, r.2 + 1)) F

private theorem anyWord_spec (p : List ℕ → Bool) (C : Rows) :
    anyWord p C = (C.any p, C.length) := by
  induction C with
  | nil => rfl
  | cons c C ih => simp [anyWord, ih]

private theorem selectRows_spec {p : List ℕ → Bool × ℕ} {q : List ℕ → Bool} {d : ℕ}
    (h : ∀ t, p t = (q t, d)) (F : Rows) : selectRows p F = (F.filter q, F.length * d) := by
  induction F with
  | nil => simp [selectRows]
  | cons t F ih =>
    simp [selectRows, h, ih, List.filter_cons, Nat.succ_mul, Nat.add_comm]

private theorem gaps_spec (C : Rows) :
    gaps C (codeFaces C) = (missingFaces C, (codeFaces C).length * C.length) := by
  unfold gaps missingFaces
  apply selectRows_spec
  intro t
  rw [anyWord_spec]
  dsimp only
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

private theorem linkTable_spec (C : Rows) (s : List ℕ) :
    linkTable C (codeFaces C) s = (linkFaces C s, (codeFaces C).length * (C.length + 1)) := by
  unfold linkTable linkFaces
  apply selectRows_spec
  intro t
  rw [anyWord_spec]
  dsimp only
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

/-- Verify blocks against missing faces, rejecting either kind of length mismatch. -/
def checkLinks (C F : Rows) : Rows → Witness → Bool × ℕ
  | [], [] => (true, 0)
  | s :: T, b :: W =>
    let r := linkTable C F s
    let a := checkBlock (r.1.map List.toFinset) b
    let z := checkLinks C F T W
    (a.1 && z.1, r.2 + a.2 + z.2)
  | _, _ => (false, 0)

/-- Verify the witness and count face comparisons, including the construction of the links. -/
def verify (C : Rows) (W : Witness) : Bool × ℕ :=
  let F := codeFaces C
  let r := gaps C F
  let z := checkLinks C F r.1 W
  (z.1, r.2 + z.2)

private theorem verify_spec (C : Rows) (W : Witness) :
    verify C W =
      ((checkLinks C (codeFaces C) (missingFaces C) W).1,
        (codeFaces C).length * C.length + (checkLinks C (codeFaces C) (missingFaces C) W).2) := by
  simp only [verify, gaps_spec]

private theorem link_spec (C : Rows) (s : List ℕ) (σ : Finset ℕ) :
    σ ∈ link (listComplex C) s.toFinset ↔ σ ∈ (linkFaces C s).map List.toFinset :=
  mem_linkFaces_iff.trans List.mem_toFinset

private theorem checkLinks_complete (C T : Rows)
    (h : ∀ s ∈ T, collapseLists (linkFaces C s)) :
    ∃ W, (checkLinks C (codeFaces C) T W).1 = true := by
  induction T with
  | nil => exact ⟨[], rfl⟩
  | cons s T ih =>
    have hc : Collapsible (link (listComplex C) s.toFinset) :=
      (collapseLists_iff_collapsible (fun _ => mem_linkFaces_iff)).mp (h s List.mem_cons_self)
    obtain ⟨t, ht⟩ := (CollapseCert.collapsible_iff_certificate (link_spec C s)).mp hc
    obtain ⟨W, hw⟩ := ih fun u hu => h u (List.mem_cons_of_mem s hu)
    refine ⟨(t.map fun p => (p.1.val, p.2.val)) :: W, ?_⟩
    simp only [checkLinks, linkTable_spec, checkBlock_encode, ht, hw, Bool.and_true]

private theorem checkLinks_sound {C T : Rows} {W : Witness}
    (h : (checkLinks C (codeFaces C) T W).1 = true) :
    (∀ s ∈ T, collapseLists (linkFaces C s)) ∧ W.length = T.length ∧
      2 * W.flatten.length + W.length ≤ (T.flatMap (linkFaces C)).length ∧
      ∀ p ∈ W.flatten, p.1 < (codeFaces C).length ∧ p.2 < (codeFaces C).length := by
  induction T generalizing W with
  | nil =>
    cases W with
    | nil => simp
    | cons => contradiction
  | cons s T ih =>
    cases W with
    | nil => contradiction
    | cons b W =>
      simp only [checkLinks, linkTable_spec, Bool.and_eq_true] at h
      obtain ⟨hc, hlen, hp⟩ := checkBlock_sound (link_spec C s) h.1
      obtain ⟨hT, heq, hsize, hidx⟩ := ih h.2
      simp only [List.length_map] at hlen hp
      refine ⟨?_, by simp [heq], ?_, ?_⟩
      · rw [List.forall_mem_cons]
        exact ⟨(collapseLists_iff_collapsible (fun _ => mem_linkFaces_iff)).mpr hc, hT⟩
      · rw [List.flatten_cons, List.length_append, List.length_cons,
          List.flatMap_cons, List.length_append]
        omega
      · intro p hmem
        rw [List.flatten_cons, List.mem_append] at hmem
        rcases hmem with hb | hw
        · have hle : (linkFaces C s).length ≤ (codeFaces C).length :=
            List.length_filter_le _ _
          exact ⟨(hp p hb).1.trans_le hle, (hp p hb).2.trans_le hle⟩
        exact hidx p hw

/-- Every missing face, including one with an empty link, is tested. -/
theorem greatLists_iff_certificate (C : Rows) :
    greatLists C ↔ ∃ W, (verify C W).1 = true := by
  simp only [verify_spec, greatLists_iff]
  exact ⟨checkLinks_complete C _, fun ⟨_, hw⟩ => (checkLinks_sound hw).1⟩

/-- Bound the number of blocks, the number of index entries plus block delimiters, and
each individual index of every accepted witness. -/
theorem verify_size_le {C : Rows} {k : ℕ} {W : Witness} (hk : ∀ c ∈ C, c.length ≤ k)
    (h : (verify C W).1 = true) :
    W.length ≤ C.length * (2 ^ k - 1) ∧
    2 * W.flatten.length + W.length ≤ (C.length * (2 ^ k - 1)) ^ 2 ∧
    ∀ p ∈ W.flatten, p.1 < C.length * (2 ^ k - 1) ∧ p.2 < C.length * (2 ^ k - 1) := by
  rw [verify_spec] at h
  obtain ⟨-, hlen, hsize, hp⟩ := checkLinks_sound h
  have hF := length_codeFaces_le hk
  exact ⟨hlen.le.trans (length_missingFaces_le hk), hsize.trans (length_all_linkFaces_le hk),
    fun p hmem => ⟨(hp p hmem).1.trans_le hF, (hp p hmem).2.trans_le hF⟩⟩

/-- Cost bound with `n` codewords and at most `B` face rows. The first summand covers the
missing-face filter. Each link contributes its membership tests and its collapse verifier. -/
def testBound (n B : ℕ) := B * n + B * (B * (n + 1) + (3 * B + 2) * (B + 1))

private theorem checkLinks_tests_le {C : Rows} {B : ℕ} (hF : (codeFaces C).length ≤ B)
    (T : Rows) (W : Witness) :
    (checkLinks C (codeFaces C) T W).2 ≤
      T.length * (B * (C.length + 1) + (3 * B + 2) * (B + 1)) := by
  induction T generalizing W with
  | nil => cases W <;> exact Nat.zero_le _
  | cons s T ih =>
    cases W with
    | nil => exact Nat.zero_le _
    | cons b W =>
      have hL : ((linkFaces C s).map List.toFinset).length ≤ B := by
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans hF
      rw [List.length_cons, Nat.succ_mul T.length, Nat.add_comm (T.length * _)]
      simp only [checkLinks, linkTable_spec]
      refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hF) ?_) (ih W)
      exact (checkBlock_tests_le _ b).trans
        (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hL) 2)
          (Nat.add_le_add_right hL 1))

/-- The face-comparison bound is cubic in the number of input words for fixed `k`. It holds
also when the certificate has out-of-range indices or the wrong number of blocks. -/
theorem verify_tests_le {C : Rows} {k : ℕ} (hk : ∀ c ∈ C, c.length ≤ k) (W : Witness) :
    (verify C W).2 ≤ testBound C.length (C.length * (2 ^ k - 1)) := by
  rw [verify_spec]
  have hF := length_codeFaces_le hk
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hF)
    ((checkLinks_tests_le hF _ W).trans (Nat.mul_le_mul_right _ (length_missingFaces_le hk)))

/-- **Theorem 5.18, bounded certificates for local greatness.** On lists presenting a code
with words of length at most `k`, a certificate uses quadratically many indices and delimiters
and can be checked with cubically many face comparisons for fixed `k`. -/
theorem locallyGreat_iff_certificate {n k : ℕ} {C : Code n} {L : Rows} (e : Fin n ↪ ℕ)
    (h : wordSet L = C.image (Finset.image e)) (hk : ∀ c ∈ L, c.length ≤ k) :
    C.LocallyGreat ↔ ∃ W, (verify L W).1 = true ∧
      2 * W.flatten.length + W.length ≤ (L.length * (2 ^ k - 1)) ^ 2 ∧
      (verify L W).2 ≤ testBound L.length (L.length * (2 ^ k - 1)) := by
  rw [← greatLists_iff_locallyGreat e h, greatLists_iff_certificate]
  exact ⟨fun ⟨W, hw⟩ => ⟨W, hw, (verify_size_le hk hw).2.1, verify_tests_le hk W⟩,
    fun ⟨W, hw, _⟩ => ⟨W, hw⟩⟩

end NeuralCodes.GreatCert
