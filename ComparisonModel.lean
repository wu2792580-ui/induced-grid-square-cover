import Certificate

namespace SquareCover.ComparisonModel

/-- Boolean answer and number of element equality tests. -/
private def lookup [DecidableEq α] (x : α) : List α → Bool × Nat
  | [] => (false,0)
  | y::ys =>
    if x=y then (true,1) else
      let r := lookup x ys
      (r.1,r.2+1)

private theorem lookup_spec [DecidableEq α] (x : α) (L : List α) :
    ((lookup x L).1 = true ↔ x ∈ L) ∧ (lookup x L).2 ≤ L.length := by
  induction L with
  | nil => simp [lookup]
  | cons y ys ih =>
    by_cases h : x=y <;> simp [lookup,h,ih.1,ih.2]

private def inclusion [DecidableEq α] (ys : List α) : List α → Bool × Nat
  | [] => (true,0)
  | x::xs =>
    let p := lookup x ys
    let q := inclusion ys xs
    (p.1 && q.1,p.2+q.2)

private theorem inclusion_spec [DecidableEq α] (ys xs : List α) :
    ((inclusion ys xs).1 = true ↔ ∀ x∈xs, x∈ys) ∧
    (inclusion ys xs).2 ≤ xs.length*ys.length := by
  induction xs with
  | nil => simp [inclusion]
  | cons x xs ih =>
    constructor
    · simp [inclusion,(lookup_spec x ys).1,ih.1]
    · simpa [inclusion,Nat.succ_mul,Nat.add_comm] using
        Nat.add_le_add (lookup_spec x ys).2 ih.2

private def distinct [DecidableEq α] : List α → Bool × Nat
  | [] => (true,0)
  | a::as =>
    let p := lookup a as
    let q := distinct as
    (!p.1 && q.1,p.2+q.2)

private theorem distinct_spec [DecidableEq α] (L : List α) :
    ((distinct L).1 = true ↔ L.Nodup) ∧ (distinct L).2 ≤ L.length*L.length := by
  induction L with
  | nil => simp [distinct]
  | cons a L ih =>
    constructor
    · simp [distinct,List.nodup_cons,← (lookup_spec a L).1,ih.1]
    · have h := Nat.add_le_add (lookup_spec a L).2 ih.2
      simp only [distinct,List.length_cons,Nat.succ_mul,Nat.mul_succ]
      omega

def verify (E : List Edge) (K : Nat) (I : List (Fin E.length)) : Bool × Nat :=
  let A := I.map (decodeIndex E)
  let B := A.flatMap boundaryList
  let p := distinct A
  let q := inclusion B E
  let r := inclusion E B
  (decide (A.length=K) && p.1 && q.1 && r.1,p.2+q.2+r.2)

private theorem boundary_length (A : List Point) :
    (A.flatMap boundaryList).length = 8*A.length := by
  induction A with
  | nil => simp
  | cons a A ih => simp [boundaryList,List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm] <;> omega

theorem verify_agrees (E : List Edge) (K : Nat) (I : List (Fin E.length)) :
    (verify E K I).1 = true ↔ checkCertificate E K I = true := by
  simp only [verify,checkCertificate,Bool.and_eq_true,decide_eq_true_eq,
    (distinct_spec _).1,(inclusion_spec ..).1,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨⟨b,a⟩,c⟩,d⟩,fun ⟨⟨⟨b,a⟩,c⟩,d⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

theorem comparison_bound (E : List Edge) (K : Nat) (I : List (Fin E.length))
    (h : I.length ≤ E.length) :
    (verify E K I).2 ≤ 17*(E.length*E.length) := by
  let A := I.map (decodeIndex E)
  let B := A.flatMap boundaryList
  have ha : A.length ≤ E.length := by simpa [A] using h
  have hb : B.length ≤ 8*E.length := (boundary_length A) ▸ Nat.mul_le_mul_left 8 ha
  have p := Nat.le_trans (distinct_spec A).2 (Nat.mul_le_mul ha ha)
  have q := Nat.le_trans (inclusion_spec B E).2 (Nat.mul_le_mul_left E.length hb)
  have r := Nat.le_trans (inclusion_spec E B).2 (Nat.mul_le_mul_right E.length hb)
  change (distinct A).2+(inclusion B E).2+(inclusion E B).2 ≤ _
  rw [← Nat.mul_assoc,E.length.mul_comm 8,Nat.mul_assoc] at q
  rw [Nat.mul_assoc] at r
  omega

#print axioms verify_agrees
#print axioms comparison_bound
end SquareCover.ComparisonModel
