import Std

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

namespace SquareCover

/-! # square-cover 形式化：第一阶段

本文件由 `tools/build.py` 生成：`src/header.lean` + `src/table.lean` + `src/footer.lean`。
内容为稿件附录 A 第 4—5 节的局部几何（三角格模板稳定性、十九行见证表）
以及第 4 节锚点算术、第 6 节预算算术的无占位证明形式化。
-/

/-- 三角格点。 -/
abbrev Point := Int × Int

/-- 区域：整数格点上的谓词。 -/
abbrev Region := Int → Int → Prop

/-- 闭邻域 N[A]：A 自身加上六个开邻居。 -/
def close (A : Region) (x y : Int) : Prop :=
  A x y ∨ A (x+1) y ∨ A x (y+1) ∨ A (x-1) (y+1) ∨
  A (x-1) y ∨ A x (y-1) ∨ A (x+1) (y-1)

/-- 六个开邻居都落在 S 中。 -/
def allSix (S : Region) (x y : Int) : Prop :=
  S (x+1) y ∧ S x (y+1) ∧ S (x-1) (y+1) ∧
  S (x-1) y ∧ S x (y-1) ∧ S (x+1) (y-1)

/-- 方向 0 的射线 R0 = {(t,0) : t ≥ 0}。 -/
def ray0 (x y : Int) : Prop := 0 ≤ x ∧ y = 0

/-- 方向 2 的射线 R2 = {(-t,t) : t ≥ 0}。 -/
def ray2 (x y : Int) : Prop := x ≤ 0 ∧ x+y = 0

/-- 方向 4 的射线 R4 = {(0,-t) : t ≥ 0}。 -/
def ray4 (x y : Int) : Prop := x = 0 ∧ y ≤ 0

/-- R0 的半径一闭邻域（附录 A.4，r = 1）。 -/
def near0 (x y : Int) : Prop := -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ x ∧ -1 ≤ x+y

/-- R2 的半径一闭邻域。 -/
def near2 (x y : Int) : Prop := -1 ≤ x+y ∧ x+y ≤ 1 ∧ -1 ≤ y ∧ x ≤ 1

/-- R4 的半径一闭邻域。 -/
def near4 (x y : Int) : Prop := -1 ≤ x ∧ x ≤ 1 ∧ x+y ≤ 1 ∧ y ≤ 1

/-! ## 附录 A.4 的半径 r 距离条件（r 为任意自然数）

`within p q r` 表示 p、q 的三个坐标差（x、y、x+y）绝对值都不超过 r，
等价于三角格距离 d_T(p,q) ≤ r；这里刻意不用 sqrt/max 定义，便于 `omega` 处理。
-/

/-- 三角格距离 d_T(p,q) = max(|x 差|, |y 差|, |x+y 差|)。 -/
def dT (p q : Point) : Nat :=
  max (max (p.1 - q.1).natAbs (p.2 - q.2).natAbs)
    ((p.1 + p.2) - (q.1 + q.2)).natAbs

/-- 整数绝对值的 ≤ r 刻画：`|a| ≤ r ↔ -r ≤ a ∧ a ≤ r`。 -/
theorem natAbs_le_iff {a : Int} {r : Nat} :
    a.natAbs ≤ r ↔ -((r:Int)) ≤ a ∧ a ≤ (r:Int) := by
  constructor
  · intro h
    have hr : ((a.natAbs : Nat) : Int) ≤ ((r : Nat) : Int) := Int.ofNat_le.mpr h
    rcases Int.natAbs_eq a with ha | ha
    · rw [ha]
      constructor <;> omega
    · rw [ha]
      constructor <;> omega
  · intro ⟨h1, h2⟩
    rcases Int.natAbs_eq a with ha | ha
    · have hh : ((a.natAbs : Nat) : Int) ≤ ((r : Nat) : Int) := by omega
      exact Int.ofNat_le.mp hh
    · have hh : ((a.natAbs : Nat) : Int) ≤ ((r : Nat) : Int) := by omega
      exact Int.ofNat_le.mp hh

/-- 三角格距离 ≤ r 的坐标形式：三个坐标差都被 r 控制。 -/
def within (p q : Point) (r : Nat) : Prop :=
  (-(r:Int) ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ (r:Int)) ∧
  (-(r:Int) ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ (r:Int)) ∧
  (-(r:Int) ≤ (p.1+p.2) - (q.1+q.2) ∧ (p.1+p.2)-(q.1+q.2) ≤ (r:Int))

/-- `within p q r` 与 `d_T(p,q) ≤ r` 的等价性。 -/
theorem within_iff_dT (p q : Point) (r : Nat) : within p q r ↔ dT p q ≤ r := by
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := h
    simp only [dT]
    rw [Nat.max_le]
    constructor
    · rw [Nat.max_le]
      exact ⟨natAbs_le_iff.mpr ⟨h1, h2⟩, natAbs_le_iff.mpr ⟨h3, h4⟩⟩
    · exact natAbs_le_iff.mpr ⟨h5, h6⟩
  · intro h
    have h12 := (Nat.max_le.mp h).1
    have h3 := (Nat.max_le.mp h).2
    have h1 := (Nat.max_le.mp h12).1
    have h2 := (Nat.max_le.mp h12).2
    exact ⟨natAbs_le_iff.mp h1, natAbs_le_iff.mp h2, natAbs_le_iff.mp h3⟩

/-- 点 p 到区域 A 的距离不超过 r：存在 A 中的 q 与 p 距离 ≤ r。 -/
def inBallOf (A : Point → Prop) (p : Point) (r : Nat) : Prop :=
  ∃ q, A q ∧ within p q r

/-- 射线 R0 的点形式。 -/
def ray0P (p : Point) : Prop := ray0 p.1 p.2

/-- 射线 R2 的点形式。 -/
def ray2P (p : Point) : Prop := ray2 p.1 p.2

/-- 射线 R4 的点形式。 -/
def ray4P (p : Point) : Prop := ray4 p.1 p.2

/-- 附录 A.4：到 R0 的距离 ≤ r 当且仅当 |y| ≤ r、x ≥ -r、x+y ≥ -r。 -/
theorem inBallRay0 (x y : Int) (r : Nat) :
    inBallOf ray0P (x,y) r ↔
      (y ≤ (r:Int) ∧ -(r:Int) ≤ y ∧ -(r:Int) ≤ x ∧ -(r:Int) ≤ x+y) := by
  constructor
  · rintro ⟨q, hq, hw⟩
    obtain ⟨qx,qy⟩ := q
    simp only [ray0P, ray0] at hq
    simp only [within] at hw
    obtain ⟨h0,hqy⟩ := hq
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩ := hw
    subst hqy
    omega
  · intro h
    obtain ⟨hy1, hy2, hx, hxy⟩ := h
    by_cases hx0 : 0 ≤ x
    · refine ⟨(x,0), ?_, ?_⟩
      · exact ⟨hx0, rfl⟩
      · simp only [within]; omega
    · refine ⟨(0,0), ?_, ?_⟩
      · exact ⟨by omega, rfl⟩
      · simp only [within]; omega

/-- 附录 A.4：到 R2 的距离 ≤ r 当且仅当 |x+y| ≤ r、y ≥ -r、x ≤ r。 -/
theorem inBallRay2 (x y : Int) (r : Nat) :
    inBallOf ray2P (x,y) r ↔
      (-(r:Int) ≤ x+y ∧ x+y ≤ (r:Int) ∧ -(r:Int) ≤ y ∧ x ≤ (r:Int)) := by
  constructor
  · rintro ⟨q, hq, hw⟩
    obtain ⟨qx,qy⟩ := q
    simp only [ray2P, ray2] at hq
    simp only [within] at hw
    obtain ⟨h0,hqsum⟩ := hq
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩ := hw
    omega
  · intro h
    obtain ⟨hs1, hs2, hy, hx⟩ := h
    by_cases hy0 : 0 ≤ y
    · refine ⟨(-y, y), ?_, ?_⟩
      · exact ⟨by omega, by omega⟩
      · simp only [within]; omega
    · refine ⟨(0,0), ?_, ?_⟩
      · exact ⟨by omega, by omega⟩
      · simp only [within]; omega

/-- 附录 A.4：到 R4 的距离 ≤ r 当且仅当 |x| ≤ r、x+y ≤ r、y ≤ r。 -/
theorem inBallRay4 (x y : Int) (r : Nat) :
    inBallOf ray4P (x,y) r ↔
      (-(r:Int) ≤ x ∧ x ≤ (r:Int) ∧ x+y ≤ (r:Int) ∧ y ≤ (r:Int)) := by
  constructor
  · rintro ⟨q, hq, hw⟩
    obtain ⟨qx,qy⟩ := q
    simp only [ray4P, ray4] at hq
    simp only [within] at hw
    obtain ⟨h0,hqy⟩ := hq
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩ := hw
    subst h0
    omega
  · intro h
    obtain ⟨hx1, hx2, hxy, hy⟩ := h
    by_cases hy0 : y ≤ 0
    · refine ⟨(0, y), ?_, ?_⟩
      · exact ⟨rfl, hy0⟩
      · simp only [within]; omega
    · refine ⟨(0,0), ?_, ?_⟩
      · exact ⟨rfl, by omega⟩
      · simp only [within]; omega

/-- 附录 A.4：同时距 R0、R2 不超过 r 的中心必在原点半径 r 内
（r = 2 即“十九个中心”论证中的球内限制）。 -/
theorem two_rays_imply_origin_02 (x y : Int) (r : Nat)
    (h0 : inBallOf ray0P (x,y) r) (h2 : inBallOf ray2P (x,y) r) :
    within (x,y) (0,0) r := by
  rw [inBallRay0] at h0
  rw [inBallRay2] at h2
  simp only [within]
  omega

/-- 附录 A.4：同时距 R0、R4 不超过 r 的中心必在原点半径 r 内。 -/
theorem two_rays_imply_origin_04 (x y : Int) (r : Nat)
    (h0 : inBallOf ray0P (x,y) r) (h4 : inBallOf ray4P (x,y) r) :
    within (x,y) (0,0) r := by
  rw [inBallRay0] at h0
  rw [inBallRay4] at h4
  simp only [within]
  omega

/-- 附录 A.4：同时距 R2、R4 不超过 r 的中心必在原点半径 r 内。 -/
theorem two_rays_imply_origin_24 (x y : Int) (r : Nat)
    (h2 : inBallOf ray2P (x,y) r) (h4 : inBallOf ray4P (x,y) r) :
    within (x,y) (0,0) r := by
  rw [inBallRay2] at h2
  rw [inBallRay4] at h4
  simp only [within]
  omega

theorem close_ray0 (x y : Int) : close ray0 x y ↔ near0 x y := by
  simp only [close, ray0, near0]
  omega

theorem close_ray2 (x y : Int) : close ray2 x y ↔ near2 x y := by
  simp only [close, ray2, near2]
  omega

theorem close_ray4 (x y : Int) : close ray4 x y ↔ near4 x y := by
  simp only [close, ray4, near4]
  omega

theorem close_union (A B : Region) (x y : Int) :
    close (fun u v => A u v ∨ B u v) x y ↔ close A x y ∨ close B x y := by
  simp only [close, or_assoc, or_left_comm, or_comm]

/-- 射线模板：核心 N(p) ⊆ N[A] 当且仅当 p ∈ A。 -/
theorem stable_ray0 (x y : Int) : allSix (close ray0) x y ↔ ray0 x y := by
  simp only [allSix, close_ray0, near0, ray0]
  omega

/-- 直线模板 R0 ∪ R3。 -/
theorem stable_line (x y : Int) :
    allSix (close (fun _ v => v = 0)) x y ↔ y = 0 := by
  simp only [allSix, close]
  omega

/-- 单点模板。 -/
theorem stable_point (x y : Int) :
    allSix (close (fun u v => u = 0 ∧ v = 0)) x y ↔ x = 0 ∧ y = 0 := by
  simp only [allSix, close]
  omega

/-- 120 度折线模板 R0 ∪ R2。 -/
theorem stable_bend (x y : Int) :
    allSix (close (fun u v => ray0 u v ∨ ray2 u v)) x y ↔
      ray0 x y ∨ ray2 x y := by
  simp only [allSix, close_union, close_ray0, close_ray2, near0, near2]
  simp only [ray0, ray2]
  omega

/-- 120 度三叉模板 R0 ∪ R2 ∪ R4。 -/
theorem stable_junction (x y : Int) :
    allSix (close (fun u v => (ray0 u v ∨ ray2 u v) ∨ ray4 u v)) x y ↔
      (ray0 x y ∨ ray2 x y) ∨ ray4 x y := by
  simp only [allSix, close_union, close_ray0, close_ray2, close_ray4,
    near0, near2, near4]
  simp only [ray0, ray2, ray4]
  omega

/-- 第 4 节锚点 a(p) = (1+2i+j, -i+j)。 -/
def anchorA (i j : Int) : Int × Int := (1+2*i+j, -i+j)

/-- 第 4 节锚点 b(p) = (2+2i+j, -i+j)。 -/
def anchorB (i j : Int) : Int × Int := (2+2*i+j, -i+j)

theorem anchorA_injective (i j k l : Int) (h : anchorA i j = anchorA k l) :
    i = k ∧ j = l := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [anchorA] at hx hy
  omega

theorem anchors_disjoint (i j k l : Int) : anchorA i j ≠ anchorB k l := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [anchorA, anchorB] at hx hy
  omega

/-! ## 附录 A.5 的五个模板别名与编号方向 -/

def tSingle : Region := fun u v => u = 0 ∧ v = 0
def tRay : Region := ray0
def tLine : Region := fun _ v => v = 0
def tBend : Region := fun u v => ray0 u v ∨ ray2 u v
def tJunction : Region := fun u v => (ray0 u v ∨ ray2 u v) ∨ ray4 u v

/-- 方向编号 0..5：0=(1,0)，1=(0,1)，2=(-1,1)，3=(-1,0)，4=(0,-1)，5=(1,-1)。 -/
def dir : Nat → Point
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

/-- 引理 3.2 的模板版：若模板稳定，则 C = S（其中
    C = S ∪ {p ∉ S : N(p) ⊆ S}，S = N[A]）。 -/
theorem core_eq_template (A : Region)
    (hstable : ∀ x y, allSix (close A) x y ↔ A x y) :
    ∀ x y, (close A x y ∨ (¬ close A x y ∧ allSix (close A) x y)) ↔ close A x y := by
  intro x y
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact h1
    · exact Or.inl ((hstable x y).mp h2)
  · intro h1
    exact Or.inl h1

/-- 五个模板的稳定性汇总为一条定理，便于审计。 -/
theorem template_stability_summary :
    (∀ x y, allSix (close tRay) x y ↔ tRay x y) ∧
    (∀ x y, allSix (close tLine) x y ↔ tLine x y) ∧
    (∀ x y, allSix (close tSingle) x y ↔ tSingle x y) ∧
    (∀ x y, allSix (close tBend) x y ↔ tBend x y) ∧
    (∀ x y, allSix (close tJunction) x y ↔ tJunction x y) :=
  ⟨stable_ray0, stable_line, stable_point, stable_bend, stable_junction⟩

/-! ## 第 6 节的预算算术 -/

theorem budget_K_decomp (F R k : Nat) : F + R + k = F + (R + k) := by
  omega

theorem budget_K_le_M (F R k n : Nat) (hk : k ≤ n) :
    F + R + k ≤ F + n + 2 * R := by
  omega

theorem within_add (p q t : Point) (m n : Nat)
    (h1 : within p q m) (h2 : within q t n) : within p t (m+n) := by
  obtain ⟨⟨a1,a2⟩,⟨a3,a4⟩,⟨a5,a6⟩⟩ := h1
  obtain ⟨⟨b1,b2⟩,⟨b3,b4⟩,⟨b5,b6⟩⟩ := h2
  simp only [within]
  constructor
  · constructor <;> omega
  · constructor
    · constructor <;> omega
    · constructor <;> omega

theorem dT_triangle (p q r : Point) : dT p r ≤ dT p q + dT q r := by
  have h := within_add p q r (dT p q) (dT q r)
    ((within_iff_dT p q _).mpr (Nat.le_refl _))
    ((within_iff_dT q r _).mpr (Nat.le_refl _))
  exact (within_iff_dT p r _).mp h

theorem within_one_cases (r t : Point) (h : within r t 1) :
    t = r ∨ t = (r.1+1, r.2) ∨ t = (r.1, r.2+1) ∨ t = (r.1-1, r.2+1) ∨
    t = (r.1-1, r.2) ∨ t = (r.1, r.2-1) ∨ t = (r.1+1, r.2-1) := by
  obtain ⟨x,y⟩ := r
  obtain ⟨u,v⟩ := t
  simp only [within, Prod.mk.injEq] at h ⊢
  omega

theorem close_of_mem_dT (T : Region) (r t : Point)
    (ht : T t.1 t.2) (h : dT r t ≤ 1) : close T r.1 r.2 := by
  have hw : within r t 1 := (within_iff_dT r t 1).mpr h
  rcases within_one_cases r t hw with hc | hc | hc | hc | hc | hc | hc
  · rw [hc] at ht; exact Or.inl ht
  · rw [hc] at ht; exact Or.inr (Or.inl ht)
  · rw [hc] at ht; exact Or.inr (Or.inr (Or.inl ht))
  · rw [hc] at ht; exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
  · rw [hc] at ht; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
  · rw [hc] at ht; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht)))))
  · rw [hc] at ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht)))))

theorem close_has_witness (A : Region) (r : Point) (h : close A r.1 r.2) :
    ∃ t : Point, A t.1 t.2 ∧ dT r t ≤ 1 := by
  rcases h with h | h | h | h | h | h | h
  · exact ⟨r, h, by simp [dT]⟩
  · refine ⟨(r.1+1, r.2), h, ?_⟩; unfold dT; simp; omega
  · refine ⟨(r.1, r.2+1), h, ?_⟩; unfold dT; simp; omega
  · refine ⟨(r.1-1, r.2+1), h, ?_⟩; unfold dT; simp; omega
  · refine ⟨(r.1-1, r.2), h, ?_⟩; unfold dT; simp; omega
  · refine ⟨(r.1, r.2-1), h, ?_⟩; unfold dT; simp; omega
  · refine ⟨(r.1+1, r.2-1), h, ?_⟩; unfold dT; simp; omega

def IsTemplate (T : Region) : Prop :=
  T = tRay ∨ T = tLine ∨ T = tSingle ∨ T = tBend ∨ T = tJunction

def LocalTemplate (A T : Region) (p : Point) : Prop :=
  IsTemplate T ∧ ∀ q : Point, dT p q ≤ 2 → (A q.1 q.2 ↔ T q.1 q.2)

theorem core_of_local_templates (A : Region)
    (hclass : ∀ p, ∃ T, LocalTemplate A T p) :
    ∀ p : Point, allSix (close A) p.1 p.2 → A p.1 p.2 := by
  intro p hsix
  obtain ⟨T, hT, heq⟩ := hclass p
  have step : ∀ r : Point, close A r.1 r.2 → dT p r ≤ 1 → close T r.1 r.2 := by
    intro r hclose hpr
    obtain ⟨t, hAt, hrt⟩ := close_has_witness A r hclose
    have hpt : dT p t ≤ 2 := by
      have := dT_triangle p r t
      omega
    exact close_of_mem_dT T r t ((heq t hpt).mp hAt) hrt
  rcases hsix with ⟨h1,h2,h3,h4,h5,h6⟩
  have hsixT : allSix (close T) p.1 p.2 :=
    ⟨step (p.1+1, p.2) h1 (by unfold dT; simp; omega),
     step (p.1, p.2+1) h2 (by unfold dT; simp; omega),
     step (p.1-1, p.2+1) h3 (by unfold dT; simp; omega),
     step (p.1-1, p.2) h4 (by unfold dT; simp; omega),
     step (p.1, p.2-1) h5 (by unfold dT; simp; omega),
     step (p.1+1, p.2-1) h6 (by unfold dT; simp; omega)⟩
  have hTp : T p.1 p.2 := by
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · exact (stable_ray0 p.1 p.2).mp hsixT
    · exact (stable_line p.1 p.2).mp hsixT
    · exact (stable_point p.1 p.2).mp hsixT
    · exact (stable_bend p.1 p.2).mp hsixT
    · exact (stable_junction p.1 p.2).mp hsixT
  exact (heq p (by simp [dT])).mpr hTp


/-- 稳定区域允许任意位置和朝向，不限于原点的五个模板。 -/
def StableRegion (T : Region) : Prop :=
  ∀ x y, allSix (close T) x y ↔ T x y

theorem stable_empty : StableRegion (fun _ _ => False) := by
  intro x y
  simp [allSix, close]

theorem stable_of_template (T : Region) (h : IsTemplate T) : StableRegion T := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact stable_ray0
  · exact stable_line
  · exact stable_point
  · exact stable_bend
  · exact stable_junction

def translateRegion (T : Region) (a b : Int) : Region :=
  fun x y => T (x-a) (y-b)

theorem stable_translate (T : Region) (h : StableRegion T) (a b : Int) :
    StableRegion (translateRegion T a b) := by
  intro x y
  have ht := h (x-a) (y-b)
  simpa only [translateRegion, allSix, close, Int.sub_eq_add_neg,
    Int.add_assoc, Int.add_left_comm, Int.add_comm] using ht

def rotateRegion (T : Region) : Region := fun x y => T (-y) (x+y)

theorem stable_rotate (T : Region) (h : StableRegion T) :
    StableRegion (rotateRegion T) := by
  intro x y
  have hc : ∀ u v, close (rotateRegion T) u v ↔ close T (-v) (u+v) := by
    intro u v
    simp only [close, rotateRegion]
    have e1 : -(v+1) = -v-1 := by omega
    have e2 : -(v-1) = -v+1 := by omega
    rw [e1, e2]
    simp only [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm,
      (show (1 : Int) + -1 = 0 from rfl), Int.add_zero, or_comm, or_left_comm, or_assoc]
  have hs : allSix (close (rotateRegion T)) x y ↔ allSix (close T) (-y) (x+y) := by
    simp only [allSix, hc]
    have e1 : -(y+1) = -y-1 := by omega
    have e2 : -(y-1) = -y+1 := by omega
    rw [e1, e2]
    simp only [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm,
      (show (1 : Int) + -1 = 0 from rfl), Int.add_zero, and_comm, and_left_comm, and_assoc]
  exact hs.trans (h (-y) (x+y))

theorem core_of_stable_local_regions (A : Region)
    (hclass : ∀ p : Point, ∃ T : Region, StableRegion T ∧
      ∀ q : Point, dT p q ≤ 2 → (A q.1 q.2 ↔ T q.1 q.2)) :
    ∀ p : Point, allSix (close A) p.1 p.2 → A p.1 p.2 := by
  intro p hsix
  obtain ⟨T, hT, heq⟩ := hclass p
  have step : ∀ r : Point, close A r.1 r.2 → dT p r ≤ 1 → close T r.1 r.2 := by
    intro r hclose hpr
    obtain ⟨t, hAt, hrt⟩ := close_has_witness A r hclose
    have hpt : dT p t ≤ 2 := by
      have := dT_triangle p r t
      omega
    exact close_of_mem_dT T r t ((heq t hpt).mp hAt) hrt
  rcases hsix with ⟨h1,h2,h3,h4,h5,h6⟩
  have hsixT : allSix (close T) p.1 p.2 :=
    ⟨step (p.1+1, p.2) h1 (by unfold dT; simp; omega),
     step (p.1, p.2+1) h2 (by unfold dT; simp; omega),
     step (p.1-1, p.2+1) h3 (by unfold dT; simp; omega),
     step (p.1-1, p.2) h4 (by unfold dT; simp; omega),
     step (p.1, p.2-1) h5 (by unfold dT; simp; omega),
     step (p.1+1, p.2-1) h6 (by unfold dT; simp; omega)⟩
  have hTp : T p.1 p.2 := (hT p.1 p.2).mp hsixT
  exact (heq p (by simp [dT])).mpr hTp

/-- 同一个半径 r 的球内，两点距离至多 2r。 -/
theorem ball_diameter_bound (c p q : Point) (r : Nat)
    (hp : dT c p ≤ r) (hq : dT c q ≤ r) : dT p q ≤ r+r := by
  have hpw := (within_iff_dT c p r).mpr hp
  have hqw := (within_iff_dT c q r).mpr hq
  apply (within_iff_dT p q (r+r)).mp
  simp only [within] at hpw hqw ⊢
  omega

theorem separated_regions_not_both_visible (A B : Point → Prop) (c : Point) (r : Nat)
    (hsep : ∀ p q, A p → B q → r+r < dT p q) :
    ¬ (inBallOf A c r ∧ inBallOf B c r) := by
  rintro ⟨⟨p,hp,hcp⟩,⟨q,hq,hcq⟩⟩
  have hd := ball_diameter_bound c p q r
    ((within_iff_dT c p r).mp hcp) ((within_iff_dT c q r).mp hcq)
  have hs := hsep p q hp hq
  omega

def shiftPoint (a p : Point) : Point := (a.1+p.1, a.2+p.2)
def turnPoint (p : Point) : Point := (-p.2,p.1+p.2)

theorem within_shift (a p q : Point) (r : Nat) :
    within (shiftPoint a p) (shiftPoint a q) r ↔ within p q r := by
  simp only [within, shiftPoint]
  omega

theorem within_turn (p q : Point) (r : Nat) :
    within (turnPoint p) (turnPoint q) r ↔ within p q r := by
  simp only [within, turnPoint]
  omega

theorem dT_shift (a p q : Point) : dT (shiftPoint a p) (shiftPoint a q) = dT p q := by
  apply Nat.le_antisymm
  · exact (within_iff_dT _ _ _).mp ((within_shift a p q _).mpr
      ((within_iff_dT p q _).mpr (Nat.le_refl _)))
  · exact (within_iff_dT _ _ _).mp ((within_shift a p q _).mp
      ((within_iff_dT _ _ _).mpr (Nat.le_refl _)))

theorem dT_turn (p q : Point) : dT (turnPoint p) (turnPoint q) = dT p q := by
  apply Nat.le_antisymm
  · exact (within_iff_dT _ _ _).mp ((within_turn p q _).mpr
      ((within_iff_dT p q _).mpr (Nat.le_refl _)))
  · exact (within_iff_dT _ _ _).mp ((within_turn p q _).mp
      ((within_iff_dT _ _ _).mpr (Nat.le_refl _)))

/-- 长 45 的规范绕路的五条闭线段，包含两端点。 -/
def roofSegment (i : Nat) (p : Point) : Prop :=
  match i with
  | 0 => 0 ≤ p.1 ∧ p.1 ≤ 15 ∧ p.2 = 0
  | 1 => p.1 = 15 ∧ 0 ≤ p.2 ∧ p.2 ≤ 5
  | 2 => 15 ≤ p.1 ∧ p.1 ≤ 20 ∧ p.2 = 5
  | 3 => 20 ≤ p.1 ∧ p.1 ≤ 25 ∧ p.1+p.2 = 25
  | 4 => 25 ≤ p.1 ∧ p.1 ≤ 40 ∧ p.2 = 0
  | _ => False

/-- 六对不相邻线段统一具有至少 5 的距离。 -/
theorem roof_nonadjacent_separated (i j : Nat) (p q : Point)
    (hi : i < 5) (hj : j < 5) (hij : i+2 ≤ j)
    (hp : roofSegment i p) (hq : roofSegment j q) : 5 ≤ dT p q := by
  by_cases hd : dT p q ≤ 4
  · have hw := (within_iff_dT p q 4).mpr hd
    have hic : i=0 ∨ i=1 ∨ i=2 := by omega
    have hjc : j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hic with rfl | rfl | rfl <;>
      rcases hjc with rfl | rfl | rfl <;>
      simp only [roofSegment, within] at hp hq hw <;> omega
  · omega

theorem roof_visible_indices_adjacent (c : Point) (i j : Nat)
    (hi : i < 5) (hj : j < 5)
    (hp : inBallOf (roofSegment i) c 2)
    (hq : inBallOf (roofSegment j) c 2) : i ≤ j+1 ∧ j ≤ i+1 := by
  obtain ⟨p,hp,hcp⟩ := hp
  obtain ⟨q,hq,hcq⟩ := hq
  have hd := ball_diameter_bound c p q 2
    ((within_iff_dT c p 2).mp hcp) ((within_iff_dT c q 2).mp hcq)
  have hd' := ball_diameter_bound c q p 2
    ((within_iff_dT c q 2).mp hcq) ((within_iff_dT c p 2).mp hcp)
  constructor
  · by_cases hh : j+2 ≤ i
    · have := roof_nonadjacent_separated j i q p hj hi hh hq hp
      omega
    · omega
  · by_cases hh : i+2 ≤ j
    · have := roof_nonadjacent_separated i j p q hi hj hh hp hq
      omega
    · omega

/-- 任意半径二球不能同时看见三条不同的绕路线段。 -/
theorem roof_no_three_visible (c : Point) (i j k : Nat)
    (hi : i < 5) (hk : k < 5) (hij : i < j) (hjk : j < k)
    (hp : inBallOf (roofSegment i) c 2)
    (hq : inBallOf (roofSegment k) c 2) : False := by
  have := roof_visible_indices_adjacent c i k hi hk hp hq
  omega

/- 由 tools/gen_witness_table.py 生成：十九行见证表逐格检查。
   A = 中心属于模板（此时六个邻居都在 N[A] 中）；
   数字 d = p + dir d 不在 N[A] 中，即该格的见证方向。 -/

/-- 第 1 行：p = (-2, 0) -/
theorem witness_row_01 :
    ¬ close tSingle (-2) 1 ∧
    ¬ close tRay (-2) 1 ∧
    tLine (-2) 0 ∧
    ¬ close tBend (-3) 1 ∧
    ¬ close tJunction (-3) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 2 行：p = (-2, 1) -/
theorem witness_row_02 :
    ¬ close tSingle (-2) 2 ∧
    ¬ close tRay (-2) 2 ∧
    ¬ close tLine (-2) 2 ∧
    ¬ close tBend (-3) 1 ∧
    ¬ close tJunction (-3) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 3 行：p = (-2, 2) -/
theorem witness_row_03 :
    ¬ close tSingle (-1) 2 ∧
    ¬ close tRay (-1) 2 ∧
    ¬ close tLine (-1) 2 ∧
    tBend (-2) 2 ∧
    tJunction (-2) 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 4 行：p = (-1, -1) -/
theorem witness_row_04 :
    ¬ close tSingle (-2) 0 ∧
    ¬ close tRay (-2) 0 ∧
    ¬ close tLine (-1) (-2) ∧
    ¬ close tBend (-2) 0 ∧
    ¬ close tJunction (-2) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 5 行：p = (-1, 0) -/
theorem witness_row_05 :
    ¬ close tSingle (-2) 1 ∧
    ¬ close tRay (-2) 1 ∧
    tLine (-1) 0 ∧
    ¬ close tBend (-2) 0 ∧
    ¬ close tJunction (-2) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 6 行：p = (-1, 1) -/
theorem witness_row_06 :
    ¬ close tSingle (-1) 2 ∧
    ¬ close tRay (-1) 2 ∧
    ¬ close tLine (-1) 2 ∧
    tBend (-1) 1 ∧
    tJunction (-1) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 7 行：p = (-1, 2) -/
theorem witness_row_07 :
    ¬ close tSingle 0 2 ∧
    ¬ close tRay 0 2 ∧
    ¬ close tLine 0 2 ∧
    ¬ close tBend 0 2 ∧
    ¬ close tJunction 0 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 8 行：p = (0, -2) -/
theorem witness_row_08 :
    ¬ close tSingle 1 (-2) ∧
    ¬ close tRay 1 (-2) ∧
    ¬ close tLine 1 (-2) ∧
    ¬ close tBend 1 (-2) ∧
    tJunction 0 (-2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 9 行：p = (0, -1) -/
theorem witness_row_09 :
    ¬ close tSingle (-1) (-1) ∧
    ¬ close tRay (-1) (-1) ∧
    ¬ close tLine 0 (-2) ∧
    ¬ close tBend (-1) (-1) ∧
    tJunction 0 (-1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 10 行：p = (0, 0) -/
theorem witness_row_10 :
    tSingle 0 0 ∧
    tRay 0 0 ∧
    tLine 0 0 ∧
    tBend 0 0 ∧
    tJunction 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 11 行：p = (0, 1) -/
theorem witness_row_11 :
    ¬ close tSingle 1 1 ∧
    ¬ close tRay 0 2 ∧
    ¬ close tLine 0 2 ∧
    ¬ close tBend 0 2 ∧
    ¬ close tJunction 0 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 12 行：p = (0, 2) -/
theorem witness_row_12 :
    ¬ close tSingle 1 2 ∧
    ¬ close tRay 1 2 ∧
    ¬ close tLine 1 2 ∧
    ¬ close tBend 1 2 ∧
    ¬ close tJunction 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 13 行：p = (1, -2) -/
theorem witness_row_13 :
    ¬ close tSingle 2 (-2) ∧
    ¬ close tRay 2 (-2) ∧
    ¬ close tLine 2 (-2) ∧
    ¬ close tBend 2 (-2) ∧
    ¬ close tJunction 2 (-2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 14 行：p = (1, -1) -/
theorem witness_row_14 :
    ¬ close tSingle 2 (-1) ∧
    ¬ close tRay 1 (-2) ∧
    ¬ close tLine 1 (-2) ∧
    ¬ close tBend 1 (-2) ∧
    ¬ close tJunction 2 (-2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 15 行：p = (1, 0) -/
theorem witness_row_15 :
    ¬ close tSingle 2 0 ∧
    tRay 1 0 ∧
    tLine 1 0 ∧
    tBend 1 0 ∧
    tJunction 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 16 行：p = (1, 1) -/
theorem witness_row_16 :
    ¬ close tSingle 2 1 ∧
    ¬ close tRay 1 2 ∧
    ¬ close tLine 1 2 ∧
    ¬ close tBend 1 2 ∧
    ¬ close tJunction 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 17 行：p = (2, -2) -/
theorem witness_row_17 :
    ¬ close tSingle 3 (-2) ∧
    ¬ close tRay 3 (-2) ∧
    ¬ close tLine 3 (-2) ∧
    ¬ close tBend 3 (-2) ∧
    ¬ close tJunction 3 (-2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 18 行：p = (2, -1) -/
theorem witness_row_18 :
    ¬ close tSingle 3 (-1) ∧
    ¬ close tRay 2 (-2) ∧
    ¬ close tLine 2 (-2) ∧
    ¬ close tBend 2 (-2) ∧
    ¬ close tJunction 2 (-2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]

/-- 第 19 行：p = (2, 0) -/
theorem witness_row_19 :
    ¬ close tSingle 3 0 ∧
    tRay 2 0 ∧
    tLine 2 0 ∧
    tBend 2 0 ∧
    tJunction 2 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [close, tSingle, tRay, tLine, tBend, tJunction, ray0, ray2, ray4]


universe u

theorem length_le_of_subset {α : Type u} [BEq α] [LawfulBEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁ ⊆ l₂ → l₂.Nodup → l₁.length ≤ l₂.length
  | [], l₂, _, _, _ => by simp
  | a :: l, l₂, h₁, hsub, h₂ => by
      have hpair := List.pairwise_cons.mp h₁
      have hnot : a ∉ l := fun h => (hpair.1 a h) rfl
      have ha : a ∈ l₂ := hsub (by simp)
      have hsub' : l ⊆ l₂.erase a := by
        intro x hx
        have hx₂ : x ∈ l₂ := hsub (by simp [hx])
        have hxa : x ≠ a := by
          intro hEq
          apply hnot
          rw [← hEq]
          exact hx
        exact (List.Nodup.mem_erase_iff h₂).mpr ⟨hxa, hx₂⟩
      have ih := length_le_of_subset hpair.2 hsub' (List.Nodup.erase a h₂)
      have hpos : 0 < l₂.length := List.length_pos_iff_exists_mem.mpr ⟨a, ha⟩
      have hlen : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha
      simp only [List.length_cons]
      omega

theorem length_eq_of_subset_antisymm {α : Type u} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h₁₂ : l₁ ⊆ l₂) (h₂₁ : l₂ ⊆ l₁) : l₁.length = l₂.length := by
  have a := length_le_of_subset h₁ h₁₂ h₂
  have b := length_le_of_subset h₂ h₂₁ h₁
  omega

theorem nodup_append_of_nodup {α : Type u} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
      (∀ x, x ∈ l₁ → x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], l₂, _, h₂, _ => by simpa using h₂
  | a :: l, l₂, h₁, h₂, hd => by
      have hpair := List.pairwise_cons.mp h₁
      have ih := nodup_append_of_nodup hpair.2 h₂
        (fun x hx => hd x (by simp [hx]))
      have hnotin : ∀ x, x ∈ l ++ l₂ → a ≠ x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hpair.1 x hx
        · intro hEq
          exact hd a (by simp) (hEq ▸ hx)
      exact List.pairwise_cons.mpr ⟨hnotin, ih⟩

theorem length_le_add_of_subset_append {α : Type u} [BEq α] [LawfulBEq α]
    {l A B : List α} (hl : l.Nodup) (hA : A.Nodup) (hB : B.Nodup)
    (hd : ∀ x, x ∈ A → x ∉ B) (hsub : l ⊆ A ++ B) :
    l.length ≤ A.length + B.length := by
  have hAB : (A ++ B).Nodup := nodup_append_of_nodup hA hB hd
  have h := length_le_of_subset hl hsub hAB
  simpa [List.length_append] using h

theorem length_filter_add_compl {α : Type u} (p : α → Bool) (l : List α) :
    l.length = (l.filter p).length + (l.filter (fun a => !p a)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases h : p a = true
      · simp [List.filter, h, ih]
        omega
      · have hf : p a = false := by
          cases hp : p a <;> simp_all
        simp [List.filter, h, hf, ih]
        omega

theorem exists_exact_size {α : Type} [DecidableEq α]
    {C Z : List α} {K : Nat}
    (hC : C.Nodup) (hZ : Z.Nodup) (hsub : Z ⊆ C)
    (hle : Z.length ≤ K) (hK : K ≤ C.length) :
    ∃ Z', Z'.Nodup ∧ Z ⊆ Z' ∧ Z' ⊆ C ∧ Z'.length = K := by
  let p : α → Bool := fun x => decide (x ∈ Z)
  let extraAll : List α := C.filter (fun x => ! p x)
  let extra : List α := extraAll.take (K - Z.length)
  refine ⟨Z ++ extra, ?_, ?_, ?_, ?_⟩
  · apply nodup_append_of_nodup hZ
    · exact List.Sublist.nodup (List.take_sublist _ _)
        (List.Sublist.nodup (List.filter_sublist (p := fun x => ! p x) (l := C)) hC)
    · intro x hxZ hxE
      have hxAll : x ∈ extraAll :=
        (List.take_sublist (K - Z.length) extraAll).subset hxE
      have hxfilter : (! p x) = true := by
        have := (List.mem_filter.mp hxAll).2
        exact this
      have hpf : p x = false := by
        cases hp : p x
        · rfl
        · simp [hp] at hxfilter
      have hnot : ¬ x ∈ Z := (decide_eq_false_iff_not).mp hpf
      exact hnot hxZ
  · intro x hx
    exact List.mem_append_left _ hx
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hsub hx
    · have hxAll : x ∈ extraAll :=
        (List.take_sublist (K - Z.length) extraAll).subset hx
      exact (List.filter_sublist (p := fun y => ! p y) (l := C)).subset hxAll
  · have hfilterLen : (C.filter p).length = Z.length := by
      have hsub1 : C.filter p ⊆ Z := by
        intro x hx
        exact (decide_eq_true_iff).mp (List.mem_filter.mp hx).2
      have hsub2 : Z ⊆ C.filter p := by
        intro x hx
        exact List.mem_filter.mpr ⟨hsub hx, (decide_eq_true_iff).mpr hx⟩
      exact length_eq_of_subset_antisymm
        (List.Sublist.nodup (List.filter_sublist (p := p) (l := C)) hC) hZ hsub1 hsub2
    have hsplit := length_filter_add_compl p C
    have hZC : Z.length ≤ C.length := length_le_of_subset hZ hsub hC
    have hsplit' : C.length = (C.filter p).length + extraAll.length := by
      simpa [extraAll] using hsplit
    have hextraAllLen : extraAll.length = C.length - Z.length := by
      omega
    have htakeLen : extra.length = K - Z.length := by
      apply List.length_take_of_le
      omega
    simp only [List.length_append]
    rw [htakeLen]
    omega

/-- 配对族 P 的端点两两不交：每个配对内部两端不同，且不同配对不共享端点。 -/
def PairwiseDisjoint (P : List (Nat × Nat)) : Prop :=
  (∀ p, p ∈ P → p.1 ≠ p.2) ∧
  (∀ p, p ∈ P → ∀ q, q ∈ P → p ≠ q →
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

/-- 端点两两不交的配对族若每个配对都被 Y 命中，则 |P| ≤ |Y|。 -/
theorem pairs_cover_le :
    ∀ (P : List (Nat × Nat)) (Y : List Nat),
      P.Nodup → Y.Nodup → PairwiseDisjoint P →
      (∀ p, p ∈ P → p.1 ∈ Y ∨ p.2 ∈ Y) → P.length ≤ Y.length
  | [], Y, _, _, _, _ => by simp
  | (a, b) :: P, Y, hP, hY, hdisj, hmeet => by
      have hpair := List.pairwise_cons.mp hP
      have hnotmem : (a, b) ∉ P := fun h => (hpair.1 (a, b) h) rfl
      have hmeetHead : a ∈ Y ∨ b ∈ Y := hmeet (a, b) (by simp)
      have hmeetTail : ∀ p, p ∈ P → p.1 ∈ Y ∨ p.2 ∈ Y := by
        intro p hp
        exact hmeet p (by simp [hp])
      have hdisjTail : PairwiseDisjoint P := by
        refine ⟨?_, ?_⟩
        · intro p hp
          exact hdisj.1 p (by simp [hp])
        · intro p hp q hq hne
          exact hdisj.2 p (by simp [hp]) q (by simp [hq]) hne
      have hnotin : ∀ p, p ∈ P → a ≠ p.1 ∧ a ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2 := by
        intro p hp
        have hne : (a, b) ≠ p := by
          intro h
          subst p
          exact hnotmem hp
        exact hdisj.2 (a, b) (by simp) p (by simp [hp]) hne
      by_cases ha : a ∈ Y
      · have hmeet' : ∀ p, p ∈ P →
            p.1 ∈ Y.erase a ∨ p.2 ∈ Y.erase a := by
          intro p hp
          obtain ⟨h1, h2, h3, h4⟩ := hnotin p hp
          rcases hmeetTail p hp with h | h
          · left
            exact (List.Nodup.mem_erase_iff hY).mpr
              ⟨fun hpa => h1 hpa.symm, h⟩
          · right
            exact (List.Nodup.mem_erase_iff hY).mpr
              ⟨fun hpa => h2 hpa.symm, h⟩
        have ih := pairs_cover_le P (Y.erase a) hpair.2
          (List.Nodup.erase a hY) hdisjTail hmeet'
        have hlen : (Y.erase a).length = Y.length - 1 :=
          List.length_erase_of_mem ha
        have hpos : 0 < Y.length := List.length_pos_iff_exists_mem.mpr ⟨a, ha⟩
        simp only [List.length_cons]
        omega
      · have hb : b ∈ Y := by
          rcases hmeetHead with h | h
          · exact absurd h ha
          · exact h
        have hmeet' : ∀ p, p ∈ P →
            p.1 ∈ Y.erase b ∨ p.2 ∈ Y.erase b := by
          intro p hp
          obtain ⟨h1, h2, h3, h4⟩ := hnotin p hp
          rcases hmeetTail p hp with h | h
          · left
            exact (List.Nodup.mem_erase_iff hY).mpr
              ⟨fun hpa => h3 hpa.symm, h⟩
          · right
            exact (List.Nodup.mem_erase_iff hY).mpr
              ⟨fun hpa => h4 hpa.symm, h⟩
        have ih := pairs_cover_le P (Y.erase b) hpair.2
          (List.Nodup.erase b hY) hdisjTail hmeet'
        have hlen : (Y.erase b).length = Y.length - 1 :=
          List.length_erase_of_mem hb
        have hpos : 0 < Y.length := List.length_pos_iff_exists_mem.mpr ⟨b, hb⟩
        simp only [List.length_cons]
        omega

def pairFamily (r : Nat) : List (Nat × Nat) :=
  (List.range r).map (fun k => (2*k+1, 2*k+2))

theorem nodup_map_of_injective {α β : Type} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: l, h => by
      have hp := List.pairwise_cons.mp h
      have ih := nodup_map_of_injective f hinj l hp.2
      have hnot : ∀ x, x ∈ l.map f → f a ≠ x := by
        intro x hx hfx
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact (hp.1 b hb) (hinj a b hfx)
      exact List.pairwise_cons.mpr ⟨hnot, ih⟩

theorem pairFamily_nodup (r : Nat) : (pairFamily r).Nodup := by
  unfold pairFamily
  apply nodup_map_of_injective
  · intro a b h
    have hfst := congrArg Prod.fst h
    simp only [Prod.mk.injEq] at hfst
    omega
  · exact List.nodup_range

theorem pairFamily_length (r : Nat) : (pairFamily r).length = r := by
  simp [pairFamily]

theorem pairFamily_disjoint (r : Nat) : PairwiseDisjoint (pairFamily r) := by
  constructor
  · intro p hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    omega
  · intro p hp q hq hne
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    rcases List.mem_map.mp hq with ⟨l, hl, rfl⟩
    have hklt : k < r := List.mem_range.mp hk
    have hllt : l < r := List.mem_range.mp hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      apply hne
      have hkl : k = l := by omega
      subst l
      rfl
    · omega
    · omega
    · intro h
      apply hne
      have hkl : k = l := by omega
      subst l
      rfl

def internalF (r i : Nat) : Bool := decide (1 ≤ i ∧ i ≤ 2*r)
def Yint (r : Nat) (Y : List Nat) : List Nat := Y.filter (internalF r)

theorem Yint_nodup (r : Nat) (Y : List Nat) (hY : Y.Nodup) : (Yint r Y).Nodup :=
  List.Sublist.nodup (List.filter_sublist (p := internalF r) (l := Y)) hY

theorem Yint_mem (r : Nat) (Y : List Nat) (i : Nat) :
    i ∈ Yint r Y ↔ i ∈ Y ∧ 1 ≤ i ∧ i ≤ 2*r := by
  rw [Yint, List.mem_filter]
  constructor
  · rintro ⟨h, hb⟩
    exact ⟨h, (decide_eq_true_iff).mp hb⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, (decide_eq_true_iff).mpr ⟨h1, h2⟩⟩

theorem pairFamily_meet (r : Nat) (Y : List Nat)
    (hcov : ∀ i, i < 2*r+1 → i ∈ Y ∨ i+1 ∈ Y) :
    ∀ p, p ∈ pairFamily r → p.1 ∈ Yint r Y ∨ p.2 ∈ Yint r Y := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
  have hklt : k < r := List.mem_range.mp hk
  have hlt : 2*k+1 < 2*r+1 := by omega
  rcases hcov (2*k+1) hlt with h | h
  · left
    rw [Yint_mem]
    exact ⟨h, by omega, by omega⟩
  · right
    rw [Yint_mem]
    exact ⟨h, by omega, by omega⟩

theorem path_internal_ge (r : Nat) (Y : List Nat) (hY : Y.Nodup)
    (hcov : ∀ i, i < 2*r+1 → i ∈ Y ∨ i+1 ∈ Y) :
    r ≤ (Yint r Y).length := by
  have hnd := Yint_nodup r Y hY
  have hdisj := pairFamily_disjoint r
  have hmeet := pairFamily_meet r Y hcov
  have h := pairs_cover_le (pairFamily r) (Yint r Y)
    (pairFamily_nodup r) hnd hdisj hmeet
  have hlen : (pairFamily r).length = r := pairFamily_length r
  rwa [hlen] at h

def pairFamilyOff (start len : Nat) : List (Nat × Nat) :=
  (List.range len).map (fun k => (start + 2*k, start + 2*k + 1))

theorem pairFamilyOff_length (start len : Nat) : (pairFamilyOff start len).length = len := by
  simp [pairFamilyOff]

theorem pairFamilyOff_nodup (start len : Nat) : (pairFamilyOff start len).Nodup := by
  unfold pairFamilyOff
  apply nodup_map_of_injective
  · intro a b h
    have hfst := congrArg Prod.fst h
    simp only [Prod.mk.injEq] at hfst
    omega
  · exact List.nodup_range

theorem pairFamilyOff_disjoint (start len : Nat) : PairwiseDisjoint (pairFamilyOff start len) := by
  constructor
  · intro p hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    omega
  · intro p hp q hq hne
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    rcases List.mem_map.mp hq with ⟨l, hl, rfl⟩
    have hklt : k < len := List.mem_range.mp hk
    have hllt : l < len := List.mem_range.mp hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      apply hne
      have hkl : k = l := by omega
      subst l
      rfl
    · omega
    · omega
    · intro h
      apply hne
      have hkl : k = l := by omega
      subst l
      rfl

theorem pairFamilyOff_meet (r start len : Nat) (Y : List Nat)
    (hcov : ∀ i, i < 2*r+1 → i ∈ Y ∨ i+1 ∈ Y)
    (hbounds : ∀ k, k < len → 1 ≤ start+2*k ∧ start+2*k+1 ≤ 2*r) :
    ∀ p, p ∈ pairFamilyOff start len → p.1 ∈ Yint r Y ∨ p.2 ∈ Yint r Y := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
  have hklt : k < len := List.mem_range.mp hk
  obtain ⟨hb1, hb2⟩ := hbounds k hklt
  have hlt : start+2*k < 2*r+1 := by omega
  rcases hcov (start+2*k) hlt with h | h
  · left
    rw [Yint_mem]
    exact ⟨h, hb1, by omega⟩
  · right
    rw [Yint_mem]
    exact ⟨h, by omega, hb2⟩

theorem path_internal_ge_endpoints (r : Nat) (Y : List Nat) (hY : Y.Nodup)
    (hcov : ∀ i, i < 2*r+1 → i ∈ Y ∨ i+1 ∈ Y)
    (h0 : 0 ∉ Y) (hlast : 2*r+1 ∉ Y) :
    r + 1 ≤ (Yint r Y).length := by
  cases r with
  | zero =>
      exfalso
      have h := hcov 0 (by omega)
      rcases h with h | h
      · exact h0 h
      · exact hlast (by simpa using h)
  | succ r' =>
      have h1 : 1 ∈ Y := by
        have h := hcov 0 (by omega)
        rcases h with h | h
        · exact absurd h h0
        · exact h
      have hlastv : 2*(r'+1) ∈ Y := by
        have h := hcov (2*(r'+1)) (by omega)
        rcases h with h | h
        · exact h
        · exact absurd h hlast
      let A := Yint (r'+1) Y
      have hAnd : A.Nodup := Yint_nodup (r'+1) Y hY
      have h1A : 1 ∈ A := by
        rw [Yint_mem]
        exact ⟨h1, by omega, by omega⟩
      have hlastA : 2*(r'+1) ∈ A := by
        rw [Yint_mem]
        exact ⟨hlastv, by omega, by omega⟩
      have hA1nd : (A.erase 1).Nodup := List.Nodup.erase 1 hAnd
      have h2ne1 : 2*(r'+1) ≠ 1 := by omega
      have hlastA1 : 2*(r'+1) ∈ A.erase 1 :=
        (List.Nodup.mem_erase_iff hAnd).mpr ⟨h2ne1, hlastA⟩
      have hmid_nd : (pairFamilyOff 2 r').Nodup := pairFamilyOff_nodup 2 r'
      have hmid_disj : PairwiseDisjoint (pairFamilyOff 2 r') := pairFamilyOff_disjoint 2 r'
      have erased_mem : ∀ x, x ∈ A → x ≠ 1 → x ≠ 2*(r'+1) →
          x ∈ (A.erase 1).erase (2*(r'+1)) := by
        intro x hx hx1 hx2
        exact (List.Nodup.mem_erase_iff hA1nd).mpr
          ⟨hx2, (List.Nodup.mem_erase_iff hAnd).mpr ⟨hx1, hx⟩⟩
      have hmeet' : ∀ p, p ∈ pairFamilyOff 2 r' →
          p.1 ∈ (A.erase 1).erase (2*(r'+1)) ∨
          p.2 ∈ (A.erase 1).erase (2*(r'+1)) := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
        have hklt : k < r' := List.mem_range.mp hk
        have hcov' := hcov (2 + 2*k) (by omega)
        rcases hcov' with h | h
        · left
          apply erased_mem (2 + 2*k) _ (by omega) (by omega)
          exact (Yint_mem (r'+1) Y (2 + 2*k)).mpr ⟨h, by omega, by omega⟩
        · right
          apply erased_mem ((2 + 2*k) + 1) _ (by omega) (by omega)
          exact (Yint_mem (r'+1) Y ((2 + 2*k) + 1)).mpr ⟨h, by omega, by omega⟩
      have hYer_nd : ((A.erase 1).erase (2*(r'+1))).Nodup :=
        List.Nodup.erase (2*(r'+1)) hA1nd
      have h := pairs_cover_le (pairFamilyOff 2 r')
        ((A.erase 1).erase (2*(r'+1))) hmid_nd hYer_nd hmid_disj hmeet'
      have hmid_len : (pairFamilyOff 2 r').length = r' := pairFamilyOff_length 2 r'
      have hlen1 : (A.erase 1).length = A.length - 1 := List.length_erase_of_mem h1A
      have hlen2 : ((A.erase 1).erase (2*(r'+1))).length = (A.erase 1).length - 1 :=
        List.length_erase_of_mem hlastA1
      have hpos1 : 0 < A.length := List.length_pos_iff_exists_mem.mpr ⟨1, h1A⟩
      have hpos2 : 0 < (A.erase 1).length :=
        List.length_pos_iff_exists_mem.mpr ⟨2*(r'+1), hlastA1⟩
      change r' + 1 + 1 ≤ A.length
      omega

def color (p : Point) : Int := (p.1 - p.2) % 3

def honeycombW (p : Point) : Prop := color p ≠ 0

def aOf (p : Point) : Point := anchorA p.1 p.2
def bOf (p : Point) : Point := anchorB p.1 p.2

theorem aOf_color (p : Point) : color (aOf p) = 1 := by
  unfold color aOf anchorA
  omega

theorem bOf_color (p : Point) : color (bOf p) = 2 := by
  unfold color bOf anchorB
  omega

theorem aOf_mem_W (p : Point) : honeycombW (aOf p) := by
  unfold honeycombW
  rw [aOf_color p]
  decide

theorem bOf_mem_W (p : Point) : honeycombW (bOf p) := by
  unfold honeycombW
  rw [bOf_color p]
  decide

def recoverA (q : Point) : Point :=
  ((q.1 - q.2 - 1) / 3, q.2 + (q.1 - q.2 - 1) / 3)

def recoverB (q : Point) : Point :=
  ((q.1 - q.2 - 2) / 3, q.2 + (q.1 - q.2 - 2) / 3)

theorem recoverA_aOf (p : Point) : recoverA (aOf p) = p := by
  obtain ⟨i,j⟩ := p
  unfold recoverA aOf anchorA
  simp only [Prod.mk.injEq]
  constructor <;> omega

theorem recoverB_bOf (p : Point) : recoverB (bOf p) = p := by
  obtain ⟨i,j⟩ := p
  unfold recoverB bOf anchorB
  simp only [Prod.mk.injEq]
  constructor <;> omega

def subP (q p : Point) : Point := (q.1 - p.1, q.2 - p.2)

def honeycombDir (d : Point) : Prop :=
  d = (1,0) ∨ d = (0,1) ∨ d = (-1,1) ∨ d = (-1,0) ∨ d = (0,-1) ∨ d = (1,-1)

theorem ab_edge_dir (i j : Int) : honeycombDir (subP (aOf (i,j)) (bOf (i,j))) := by
  unfold honeycombDir subP aOf bOf anchorA anchorB
  right; right; right; left
  simp only [Prod.mk.injEq]
  constructor <;> omega

theorem horiz_edge_dir (i j : Int) :
    honeycombDir (subP (aOf (i+1,j)) (bOf (i,j))) := by
  unfold honeycombDir subP aOf bOf anchorA anchorB
  right; right; right; right; right
  ext <;> omega

theorem vert_edge_dir (i j : Int) :
    honeycombDir (subP (aOf (i,j+1)) (bOf (i,j))) := by
  unfold honeycombDir subP aOf bOf anchorA anchorB
  right; left
  ext <;> omega

theorem map_aOf_nodup {P : List Point} (hP : P.Nodup) : (P.map aOf).Nodup := by
  apply nodup_map_of_injective
  · intro x y h
    obtain ⟨i,j⟩ := x
    obtain ⟨k,l⟩ := y
    exact Prod.ext (anchorA_injective i j k l h).1 (anchorA_injective i j k l h).2
  · exact hP

theorem anchorB_injective (i j k l : Int) (h : anchorB i j = anchorB k l) :
    i = k ∧ j = l := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [anchorB] at hx hy
  omega

theorem map_bOf_nodup {P : List Point} (hP : P.Nodup) : (P.map bOf).Nodup := by
  apply nodup_map_of_injective
  · intro x y h
    obtain ⟨i,j⟩ := x
    obtain ⟨k,l⟩ := y
    exact Prod.ext (anchorB_injective i j k l h).1 (anchorB_injective i j k l h).2
  · exact hP

theorem map_aOf_bOf_disjoint {P : List Point} :
    ∀ x, x ∈ P.map aOf → x ∉ P.map bOf := by
  intro x hx hy
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  rcases List.mem_map.mp hy with ⟨q, hq, hqeq⟩
  exact anchors_disjoint p.1 p.2 q.1 q.2 hqeq.symm

theorem subdivision_size_bound (P R : List Point)
    (hP : P.Nodup) (hR : R.Nodup)
    (hsub : R ⊆ (P.map aOf) ++ (P.map bOf)) :
    R.length ≤ 2 * P.length := by
  have hA : (P.map aOf).Nodup := map_aOf_nodup hP
  have hB : (P.map bOf).Nodup := map_bOf_nodup hP
  have h := length_le_add_of_subset_append hR hA hB (map_aOf_bOf_disjoint (P := P)) hsub
  simp only [List.length_map] at h
  omega

structure Ports where
  w : Bool
  s : Bool
  e : Bool
  n : Bool

def bit (b : Bool) : Nat := if b then 1 else 0

def cntA (P : Ports) : Nat := bit P.w + bit P.s
def cntB (P : Ports) : Nat := bit P.e + bit P.n

def keptA (P : Ports) : Prop := cntA P > 0 ∨ (cntA P = 0 ∧ cntB P = 0)
def keptB (P : Ports) : Prop := cntB P > 0

def degA (P : Ports) : Nat := cntA P + (if cntB P > 0 then 1 else 0)
def degB (P : Ports) : Nat := cntB P + (if cntA P > 0 then 1 else 0)

theorem degree_le_three (P : Ports) (h3 : cntA P + cntB P ≤ 3) :
    degA P ≤ 3 ∧ degB P ≤ 3 := by
  unfold degA degB
  split <;> split <;> omega

/-- 两组端口都非空时：代表点度数等于原点度数，非代表点度数为二。 -/
theorem both_sides_degree (P : Ports) (h3 : cntA P + cntB P ≤ 3)
    (hA : 0 < cntA P) (hB : 0 < cntB P) :
    (cntB P ≤ cntA P ∧ degA P = cntA P + cntB P ∧ degB P = 2) ∨
    (cntA P < cntB P ∧ degB P = cntA P + cntB P ∧ degA P = 2) := by
  unfold degA degB
  have hbpos : cntB P > 0 := hB
  have hapos : cntA P > 0 := hA
  simp only [if_pos hbpos, if_pos hapos]
  by_cases h : cntB P ≤ cntA P
  · left
    have hb1 : cntB P = 1 := by omega
    refine ⟨h, by omega, ?_⟩
    omega
  · right
    have ha1 : cntA P = 1 := by omega
    refine ⟨by omega, by omega, ?_⟩
    omega

/-- 只用 A 侧（W/S）时，保留的 a 点度数就是原点度数。 -/
theorem one_side_A_degree (P : Ports) (hB : cntB P = 0) :
    degA P = cntA P := by
  unfold degA
  have : ¬ (cntB P > 0) := by omega
  simp [this]

/-- 只用 B 侧（E/N）时，保留的 b 点度数就是原点度数。 -/
theorem one_side_B_degree (P : Ports) (hA : cntA P = 0) :
    degB P = cntB P := by
  unfold degB
  have : ¬ (cntA P > 0) := by omega
  simp [this]

/-- 孤点用 a 表示，度数为零。 -/
theorem isolated_degree (P : Ports) (hA : cntA P = 0) (hB : cntB P = 0) :
    degA P = 0 := by
  unfold degA
  have : ¬ (cntB P > 0) := by omega
  simp [this, hA]

def minorityPort (P : Ports) (i : Nat) : Prop :=
  if cntB P≤cntA P then
    (i=2 ∧ P.e=true) ∨ (i=3 ∧ P.n=true)
  else (i=0 ∧ P.w=true) ∨ (i=1 ∧ P.s=true)

/-- 两侧非空、总度数至多三时，内部连接边对应唯一少数侧端口。 -/
theorem minority_port_unique (P : Ports)
    (h3 : cntA P+cntB P≤3) (ha : 0<cntA P) (hb : 0<cntB P) :
    ∃ i, minorityPort P i ∧ ∀ j, minorityPort P j → j=i := by
  obtain ⟨w,s,e,n⟩ := P
  cases w <;> cases s <;> cases e <;> cases n <;>
    simp_all [cntA,cntB,bit,minorityPort]

/-- 指定端口所属原边后，内部连接边的原边归属也唯一。 -/
theorem minority_edge_owner_unique (P : Ports) (owner : Nat → Nat)
    (h3 : cntA P+cntB P≤3) (ha : 0<cntA P) (hb : 0<cntB P) :
    ∃ edge, (∃ i, minorityPort P i ∧ owner i=edge) ∧
      ∀ j, minorityPort P j → owner j=edge := by
  obtain ⟨i,hi,hu⟩ := minority_port_unique P h3 ha hb
  refine ⟨owner i,⟨i,hi,rfl⟩,?_⟩
  intro j hj
  rw [hu j hj]

def SameEdge (p q r s : Point) : Prop :=
  (p = r ∧ q = s) ∨ (p = s ∧ q = r)

def extH (i j : Int) : Point × Point := (bOf (i,j), aOf (i+1,j))
def extV (i j : Int) : Point × Point := (bOf (i,j), aOf (i,j+1))
def intE (i j : Int) : Point × Point := (aOf (i,j), bOf (i,j))

theorem extH_inj (i j k l : Int)
    (h : SameEdge (bOf (i,j)) (aOf (i+1,j)) (bOf (k,l)) (aOf (k+1,l))) :
    i = k ∧ j = l := by
  unfold SameEdge at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact anchorB_injective i j k l h1
  · exact absurd h1.symm (anchors_disjoint (k+1) l i j)

theorem extV_inj (i j k l : Int)
    (h : SameEdge (bOf (i,j)) (aOf (i,j+1)) (bOf (k,l)) (aOf (k,l+1))) :
    i = k ∧ j = l := by
  unfold SameEdge at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact anchorB_injective i j k l h1
  · exact absurd h1.symm (anchors_disjoint (k) (l+1) i j)

theorem extH_extV_ne (i j k l : Int) :
    ¬ SameEdge (bOf (i,j)) (aOf (i+1,j)) (bOf (k,l)) (aOf (k,l+1)) := by
  intro h
  unfold SameEdge at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hik := anchorB_injective i j k l h1
    obtain ⟨hik1, hik2⟩ := hik
    subst k
    subst l
    have ha := anchorA_injective (i+1) j i (j+1) h2
    obtain ⟨ha1, ha2⟩ := ha
    omega
  · exact absurd h1.symm (anchors_disjoint (k) (l+1) i j)

theorem int_inj (i j k l : Int)
    (h : SameEdge (aOf (i,j)) (bOf (i,j)) (aOf (k,l)) (bOf (k,l))) :
    i = k ∧ j = l := by
  unfold SameEdge at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact anchorA_injective i j k l h1
  · exfalso
    exact (anchors_disjoint i j k l) h1

theorem extH_int_ne (i j u v : Int) :
    ¬ SameEdge (bOf (i,j)) (aOf (i+1,j)) (aOf (u,v)) (bOf (u,v)) := by
  intro h
  unfold SameEdge at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h1.symm (anchors_disjoint (u) (v) i j)
  · have hik := anchorB_injective i j u v h1
    obtain ⟨hik1, hik2⟩ := hik
    subst u
    subst v
    have ha := anchorA_injective (i+1) j i j h2
    obtain ⟨ha1, ha2⟩ := ha
    omega

theorem extV_int_ne (i j u v : Int) :
    ¬ SameEdge (bOf (i,j)) (aOf (i,j+1)) (aOf (u,v)) (bOf (u,v)) := by
  intro h
  unfold SameEdge at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h1.symm (anchors_disjoint (u) (v) i j)
  · have hik := anchorB_injective i j u v h1
    obtain ⟨hik1, hik2⟩ := hik
    subst u
    subst v
    have ha := anchorA_injective i (j+1) i j h2
    obtain ⟨ha1, ha2⟩ := ha
    omega

def extEdge (e : Point × Point) : Point × Point := (bOf e.1, aOf e.2)
def intEdge (p : Point) : Point × Point := (aOf p, bOf p)

theorem extEdge_inj (e e' : Point × Point) (h : extEdge e = extEdge e') : e = e' := by
  obtain ⟨p, q⟩ := e
  obtain ⟨p', q'⟩ := e'
  have h1 : bOf p = bOf p' := congrArg Prod.fst h
  have h2 : aOf q = aOf q' := congrArg Prod.snd h
  have hp := anchorB_injective p.1 p.2 p'.1 p'.2 h1
  have hq := anchorA_injective q.1 q.2 q'.1 q'.2 h2
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  exact Prod.ext (Prod.ext hp1 hp2) (Prod.ext hq1 hq2)

theorem intEdge_inj (p p' : Point) (h : intEdge p = intEdge p') : p = p' := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := p'
  have h1 : aOf (i,j) = aOf (i',j') := congrArg Prod.fst h
  have h2 : bOf (i,j) = bOf (i',j') := congrArg Prod.snd h
  have hp := anchorA_injective i j i' j' h1
  have hq := anchorB_injective i j i' j' h2
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  simp only [Prod.mk.injEq]
  exact ⟨hp1, hp2⟩

theorem extEdge_intEdge_disjoint (e : Point × Point) (p : Point)
    (hne : e.1 ≠ e.2) :
    ¬ SameEdge (bOf e.1) (aOf e.2) (aOf p) (bOf p) := by
  intro h
  unfold SameEdge at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (anchors_disjoint p.1 p.2 e.1.1 e.1.2) h1.symm
  · have he1 := anchorB_injective e.1.1 e.1.2 p.1 p.2 h1
    have he2 := anchorA_injective e.2.1 e.2.2 p.1 p.2 h2
    obtain ⟨h11, h12⟩ := he1
    obtain ⟨h21, h22⟩ := he2
    apply hne
    exact Prod.ext (by omega) (by omega)

theorem subdivision_edges_nodup (E : List (Point × Point)) (I : List Point)
    (hE : E.Nodup) (hI : I.Nodup)
    (hdistinct : ∀ e, e ∈ E → e.1 ≠ e.2) :
    (E.map extEdge ++ I.map intEdge).Nodup := by
  have hinjE : ∀ a b, extEdge a = extEdge b → a = b := extEdge_inj
  have hinjI : ∀ a b, intEdge a = intEdge b → a = b := intEdge_inj
  have hExt : (E.map extEdge).Nodup := nodup_map_of_injective extEdge hinjE E hE
  have hInt : (I.map intEdge).Nodup := nodup_map_of_injective intEdge hinjI I hI
  apply nodup_append_of_nodup hExt hInt
  intro x hxE hxI
  rcases List.mem_map.mp hxE with ⟨e, he, rfl⟩
  rcases List.mem_map.mp hxI with ⟨p, hp, hpeq⟩
  refine extEdge_intEdge_disjoint e p (hdistinct e he) ?_
  exact Or.inl ⟨(congrArg Prod.fst hpeq).symm, (congrArg Prod.snd hpeq).symm⟩

structure SubdivGraph where
  verts : List Point
  edges : List (Point × Point)
  hverts : verts.Nodup
  hedges : edges.Nodup
  ends : ∀ e, e ∈ edges → e.1 ∈ verts ∧ e.2 ∈ verts
  noloops : ∀ e, e ∈ edges → e.1 ≠ e.2

theorem extEdge_noloop (e : Point × Point) : (extEdge e).1 ≠ (extEdge e).2 := by
  intro h
  exact (anchors_disjoint e.2.1 e.2.2 e.1.1 e.1.2) h.symm

theorem intEdge_noloop (p : Point) : (intEdge p).1 ≠ (intEdge p).2 := by
  intro h
  exact (anchors_disjoint p.1 p.2 p.1 p.2) h

theorem assemble_edge_count (E : List (Point × Point)) (I : List Point) :
    (E.map extEdge ++ I.map intEdge).length = E.length + I.length := by
  simp only [List.length_append, List.length_map]

theorem assemble_subdiv_graph (P : List Point) (E : List (Point × Point))
    (I : List Point) (R : List Point)
    (hP : P.Nodup) (hRnd : R.Nodup)
    (hRsub : R ⊆ (P.map aOf) ++ (P.map bOf))
    (hE : E.Nodup) (hI : I.Nodup)
    (hdistinct : ∀ e, e ∈ E → e.1 ≠ e.2)
    (hendsE : ∀ e, e ∈ E → bOf e.1 ∈ R ∧ aOf e.2 ∈ R)
    (hendsI : ∀ p, p ∈ I → aOf p ∈ R ∧ bOf p ∈ R) :
    ∃ G : SubdivGraph, G.verts = R ∧
      G.edges = E.map extEdge ++ I.map intEdge ∧
      G.verts.length ≤ 2 * P.length := by
  have hEdges : (E.map extEdge ++ I.map intEdge).Nodup :=
    subdivision_edges_nodup E I hE hI hdistinct
  refine ⟨{
    verts := R
    edges := E.map extEdge ++ I.map intEdge
    hverts := hRnd
    hedges := hEdges
    ends := ?_
    noloops := ?_ }, rfl, rfl, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact hendsE e0 he0
    · rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
      exact hendsI p hp
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact extEdge_noloop e0
    · rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
      exact intEdge_noloop p
  · exact subdivision_size_bound P R hP hRnd hRsub

def keptAB (Q : Ports) : Bool :=
  decide (cntA Q > 0) || (decide (cntA Q = 0) && decide (cntB Q = 0))

def keptBB (Q : Ports) : Bool := decide (cntB Q > 0)

def keptVerts (ports : Point → Ports) (P : List Point) : List Point :=
  (P.filter (fun p => keptAB (ports p))).map (fun p => aOf p) ++
  (P.filter (fun p => keptBB (ports p))).map (fun p => bOf p)

theorem keptVerts_nodup (ports : Point → Ports) (P : List Point) (hP : P.Nodup) :
    (keptVerts ports P).Nodup := by
  unfold keptVerts
  have hA : ((P.filter (fun p => keptAB (ports p))).map (fun p => aOf p)).Nodup := by
    apply nodup_map_of_injective
    · intro a b h
      obtain ⟨ha1, ha2⟩ := anchorA_injective a.1 a.2 b.1 b.2 h
      exact Prod.ext ha1 ha2
    · exact List.Sublist.nodup (List.filter_sublist (p := fun p => keptAB (ports p)) (l := P)) hP
  have hB : ((P.filter (fun p => keptBB (ports p))).map (fun p => bOf p)).Nodup := by
    apply nodup_map_of_injective
    · intro a b h
      obtain ⟨ha1, ha2⟩ := anchorB_injective a.1 a.2 b.1 b.2 h
      exact Prod.ext ha1 ha2
    · exact List.Sublist.nodup (List.filter_sublist (p := fun p => keptBB (ports p)) (l := P)) hP
  apply nodup_append_of_nodup hA hB
  intro x hx hy
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  rcases List.mem_map.mp hy with ⟨q, hq, hqeq⟩
  exact (anchors_disjoint p.1 p.2 q.1 q.2) hqeq.symm

theorem keptVerts_subset (ports : Point → Ports) (P : List Point) :
    keptVerts ports P ⊆ (P.map (fun p => aOf p)) ++ (P.map (fun p => bOf p)) := by
  intro x hx
  unfold keptVerts at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)
  · rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)

theorem mem_keptVerts_a (ports : Point → Ports) (P : List Point) (p : Point)
    (hpP : p ∈ P) (hA : 0 < cntA (ports p)) : aOf p ∈ keptVerts ports P := by
  unfold keptVerts
  have hka : keptAB (ports p) = true := by
    unfold keptAB
    rw [decide_eq_true_iff.mpr hA]
    simp
  exact List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpP, hka⟩, rfl⟩)

theorem mem_keptVerts_b (ports : Point → Ports) (P : List Point) (p : Point)
    (hpP : p ∈ P) (hB : 0 < cntB (ports p)) : bOf p ∈ keptVerts ports P := by
  unfold keptVerts
  have hkb : keptBB (ports p) = true := decide_eq_true_iff.mpr hB
  exact List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpP, hkb⟩, rfl⟩)

theorem assemble_subdiv_graph_auto (P : List Point) (ports : Point → Ports)
    (E : List (Point × Point)) (I : List Point)
    (hP : P.Nodup) (hE : E.Nodup) (hI : I.Nodup)
    (hEorigins : ∀ e, e ∈ E → e.1 ∈ P ∧ e.2 ∈ P)
    (hEports : ∀ e, e ∈ E → 0 < cntB (ports e.1) ∧ 0 < cntA (ports e.2))
    (hIorigins : ∀ p, p ∈ I → p ∈ P)
    (hIports : ∀ p, p ∈ I → 0 < cntA (ports p) ∧ 0 < cntB (ports p))
    (hdistinct : ∀ e, e ∈ E → e.1 ≠ e.2) :
    ∃ G : SubdivGraph, G.verts = keptVerts ports P ∧
      G.edges = E.map extEdge ++ I.map intEdge ∧
      G.verts.length ≤ 2 * P.length := by
  have hRnd : (keptVerts ports P).Nodup := keptVerts_nodup ports P hP
  have hRsub : keptVerts ports P ⊆ (P.map (fun p => aOf p)) ++ (P.map (fun p => bOf p)) :=
    keptVerts_subset ports P
  have hendsE : ∀ e, e ∈ E → bOf e.1 ∈ keptVerts ports P ∧ aOf e.2 ∈ keptVerts ports P := by
    intro e he
    obtain ⟨he1, he2⟩ := hEorigins e he
    obtain ⟨hb, ha⟩ := hEports e he
    exact ⟨mem_keptVerts_b ports P e.1 he1 hb, mem_keptVerts_a ports P e.2 he2 ha⟩
  have hendsI : ∀ p, p ∈ I → aOf p ∈ keptVerts ports P ∧ bOf p ∈ keptVerts ports P := by
    intro p hp
    obtain ⟨ha, hb⟩ := hIports p hp
    exact ⟨mem_keptVerts_a ports P p (hIorigins p hp) ha,
           mem_keptVerts_b ports P p (hIorigins p hp) hb⟩
  exact assemble_subdiv_graph P E I (keptVerts ports P) hP hRnd hRsub hE hI hdistinct hendsE hendsI

def AdjIn (edges : List (Point × Point)) (u v : Point) : Prop :=
  (u, v) ∈ edges ∨ (v, u) ∈ edges

def IsPathIn (edges : List (Point × Point)) : List Point → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => AdjIn edges u v ∧ IsPathIn edges (v :: rest)

theorem adj_extEdge (E : List (Point × Point)) (I : List Point) (e : Point × Point)
    (he : e ∈ E) :
    AdjIn (E.map extEdge ++ I.map intEdge) (bOf e.1) (aOf e.2) :=
  Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))

theorem adj_intEdge (E : List (Point × Point)) (I : List Point) (p : Point)
    (hp : p ∈ I) :
    AdjIn (E.map extEdge ++ I.map intEdge) (aOf p) (bOf p) :=
  Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

theorem path_extEdge (E : List (Point × Point)) (I : List Point) (e : Point × Point)
    (he : e ∈ E) :
    IsPathIn (E.map extEdge ++ I.map intEdge) [bOf e.1, aOf e.2] := by
  simp only [IsPathIn]
  exact ⟨adj_extEdge E I e he, trivial⟩

theorem path_intEdge (E : List (Point × Point)) (I : List Point) (p : Point)
    (hp : p ∈ I) :
    IsPathIn (E.map extEdge ++ I.map intEdge) [aOf p, bOf p] := by
  simp only [IsPathIn]
  exact ⟨adj_intEdge E I p hp, trivial⟩

theorem path_both (E : List (Point × Point)) (I : List Point) (e : Point × Point)
    (he : e ∈ E) (hp : e.1 ∈ I) (hq : e.2 ∈ I) :
    IsPathIn (E.map extEdge ++ I.map intEdge)
      [aOf e.1, bOf e.1, aOf e.2, bOf e.2] := by
  simp only [IsPathIn]
  exact ⟨adj_intEdge E I e.1 hp, adj_extEdge E I e he, adj_intEdge E I e.2 hq, trivial⟩

/-- 一条原边 e=(u,v) 的路径证书：r 为半长，c 为内部选中点数；
left/right 表示两端是否被原顶点覆盖 X 选中。 -/
structure EdgeCert where
  u : Nat
  v : Nat
  r : Nat
  c : Nat
  left : Bool
  right : Bool
  h_ge : r ≤ c
  h_extra : (left = false ∧ right = false) → r + 1 ≤ c

def edgeOf (c : EdgeCert) : Nat × Nat := (c.u, c.v)

def IsVC (E : List (Nat × Nat)) (X : List Nat) : Prop :=
  ∀ e, e ∈ E → e.1 ∈ X ∨ e.2 ∈ X

def bothFalse (c : EdgeCert) : Bool := !c.left && !c.right

def uncoveredC (C : List EdgeCert) : List EdgeCert :=
  C.filter bothFalse

def repair (C : List EdgeCert) (X : List Nat) : List Nat :=
  X ++ (uncoveredC C).map (fun c => c.u)

/-- 路径证书的全族求和下界：`Σr + #(两端都未选) ≤ Σc`。 -/
theorem sum_lower (C : List EdgeCert) :
    (C.map (fun c => c.r)).sum + (uncoveredC C).length ≤
      (C.map (fun c => c.c)).sum := by
  induction C with
  | nil => simp [uncoveredC]
  | cons p t ih =>
      have hsumR : (p :: t).map (fun c => c.r) = p.r :: t.map (fun c => c.r) := rfl
      have hsumC : (p :: t).map (fun c => c.c) = p.c :: t.map (fun c => c.c) := rfl
      rw [hsumR, hsumC, List.sum_cons, List.sum_cons]
      by_cases hb : bothFalse p = true
      · have hboth : p.left = false ∧ p.right = false := by
          simp [bothFalse] at hb
          exact hb
        have hfilter : uncoveredC (p :: t) = p :: uncoveredC t := by
          simp only [uncoveredC]
          rw [List.filter_cons_of_pos hb]
        rw [hfilter, List.length_cons]
        have hp := p.h_extra hboth
        omega
      · have hfilter : uncoveredC (p :: t) = uncoveredC t := by
          simp only [uncoveredC]
          rw [List.filter_cons_of_neg hb]
        rw [hfilter]
        have hp := p.h_ge
        omega

theorem repair_length (C : List EdgeCert) (X : List Nat) :
    (repair C X).length = X.length + (uncoveredC C).length := by
  simp [repair, List.length_append, List.length_map]

theorem repair_cover (C : List EdgeCert) (X : List Nat)
    (hflags : ∀ c, c ∈ C →
      (c.left = false ↔ c.u ∉ X) ∧ (c.right = false ↔ c.v ∉ X)) :
    IsVC (C.map edgeOf) (repair C X) := by
  intro e he
  rcases List.mem_map.mp he with ⟨c, hc, rfl⟩
  by_cases hu : c.u ∈ X
  · left
    exact List.mem_append_left _ hu
  · by_cases hv : c.v ∈ X
    · right
      exact List.mem_append_left _ hv
    · have hlf : c.left = false := (hflags c hc).1.mpr hu
      have hrf : c.right = false := (hflags c hc).2.mpr hv
      left
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨c, ?_, rfl⟩
      apply List.mem_filter.mpr
      refine ⟨hc, ?_⟩
      simp [bothFalse, hlf, hrf]

/-- §6.1 反向解码的算术骨架：若总覆盖预算不超过 `R + k`，
则存在原图顶点覆盖 X'，且 |X'| ≤ k。 -/
theorem reverse_decode (C : List EdgeCert) (X : List Nat) (k : Nat)
    (hflags : ∀ c, c ∈ C →
      (c.left = false ↔ c.u ∉ X) ∧ (c.right = false ↔ c.v ∉ X))
    (hbudget : X.length + (C.map (fun c => c.c)).sum ≤
      (C.map (fun c => c.r)).sum + k) :
    ∃ X' : List Nat, IsVC (C.map edgeOf) X' ∧ X'.length ≤ k := by
  refine ⟨repair C X, repair_cover C X hflags, ?_⟩
  rw [repair_length]
  have hsl := sum_lower C
  omega

/-- 一条长度 `2r+1` 的路径覆盖：y 是 0..2r+1 中被选的点。 -/
structure PathCover where
  r : Nat
  y : List Nat
  hnd : y.Nodup
  hcov : ∀ i, i < 2*r+1 → i ∈ y ∨ i+1 ∈ y

/-- 把真实路径覆盖转成 EdgeCert：c 为内部选中点数，left/right 为两端是否被选。 -/
def PathCover.toCert (pc : PathCover) : EdgeCert :=
  { u := 0
    v := 2*pc.r+1
    r := pc.r
    c := (Yint pc.r pc.y).length
    left := decide (0 ∈ pc.y)
    right := decide (2*pc.r+1 ∈ pc.y)
    h_ge := path_internal_ge pc.r pc.y pc.hnd pc.hcov
    h_extra := by
      intro h
      obtain ⟨hl, hr⟩ := h
      have h0 : 0 ∉ pc.y := of_decide_eq_false hl
      have hlast : 2*pc.r+1 ∉ pc.y := of_decide_eq_false hr
      exact path_internal_ge_endpoints pc.r pc.y pc.hnd pc.hcov h0 hlast }

theorem toCert_c (pc : PathCover) :
    (PathCover.toCert pc).c = (Yint pc.r pc.y).length := rfl

/-- 全选覆盖：非空性示例，说明 PathCover / EdgeCert 可实例化。 -/
def fullCover (r : Nat) : PathCover :=
  { r := r
    y := List.range (2*r+2)
    hnd := List.nodup_range
    hcov := by
      intro i hi
      left
      exact List.mem_range.mpr (by omega) }

def evens (r : Nat) : List Nat := (List.range r).map (fun k => 2*k+2)
def odds (r : Nat) : List Nat := (List.range r).map (fun k => 2*k+1)
def noneMid (r : Nat) : List Nat := (List.range (r-1)).map (fun k => 2*k+3)

def y_left (r : Nat) : List Nat := 0 :: evens r
def y_right (r : Nat) : List Nat := odds r ++ [2*r+1]
def y_none (r : Nat) : List Nat := 1 :: 2*r :: noneMid r

theorem mem_evens {r x : Nat} : x ∈ evens r ↔ ∃ k, k < r ∧ x = 2*k+2 := by
  unfold evens
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, List.mem_range.mp hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, List.mem_range.mpr hk, rfl⟩

theorem mem_odds {r x : Nat} : x ∈ odds r ↔ ∃ k, k < r ∧ x = 2*k+1 := by
  unfold odds
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, List.mem_range.mp hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, List.mem_range.mpr hk, rfl⟩

theorem mem_noneMid {r x : Nat} : x ∈ noneMid r ↔ ∃ k, k < r-1 ∧ x = 2*k+3 := by
  unfold noneMid
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, List.mem_range.mp hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, List.mem_range.mpr hk, rfl⟩

theorem internalF_true {r x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ 2*r) : internalF r x = true := by
  rw [internalF, decide_eq_true_iff]
  exact ⟨h1, h2⟩

theorem internalF_zero (r : Nat) : internalF r 0 = false := by
  rw [internalF, decide_eq_false_iff_not]
  omega

theorem internalF_last (r : Nat) : internalF r (2*r+1) = false := by
  rw [internalF, decide_eq_false_iff_not]
  omega

theorem evens_nodup (r : Nat) : (evens r).Nodup := by
  unfold evens
  apply nodup_map_of_injective
  · intro a b h
    omega
  · exact List.nodup_range

theorem odds_nodup (r : Nat) : (odds r).Nodup := by
  unfold odds
  apply nodup_map_of_injective
  · intro a b h
    omega
  · exact List.nodup_range

theorem noneMid_nodup (r : Nat) : (noneMid r).Nodup := by
  unfold noneMid
  apply nodup_map_of_injective
  · intro a b h
    omega
  · exact List.nodup_range

theorem y_left_nodup (r : Nat) : (y_left r).Nodup := by
  unfold y_left
  have h0 : 0 ∉ evens r := by
    rw [mem_evens]
    rintro ⟨k, hk, h⟩
    omega
  apply List.pairwise_cons.mpr
  refine ⟨?_, evens_nodup r⟩
  intro x hx h0x
  exact h0 (h0x.symm ▸ hx)

theorem y_right_nodup (r : Nat) : (y_right r).Nodup := by
  unfold y_right
  apply nodup_append_of_nodup (odds_nodup r) (by simp)
  intro x hx hxlast
  rw [mem_odds] at hx
  rw [List.mem_singleton] at hxlast
  obtain ⟨k, hk, h⟩ := hx
  omega

theorem y_none_nodup (r : Nat) (_hr : 1 ≤ r) : (y_none r).Nodup := by
  unfold y_none
  have h1 : 1 ∉ 2*r :: noneMid r := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · omega
    · rw [mem_noneMid] at h
      obtain ⟨k, hk, hk2⟩ := h
      omega
  have h2 : 2*r ∉ noneMid r := by
    intro h
    rw [mem_noneMid] at h
    obtain ⟨k, hk, hk2⟩ := h
    omega
  apply List.pairwise_cons.mpr
  refine ⟨?_, ?_⟩
  · intro x hx h1x
    exact h1 (h1x.symm ▸ hx)
  · apply List.pairwise_cons.mpr
    refine ⟨?_, noneMid_nodup r⟩
    intro x hx h2x
    exact h2 (h2x.symm ▸ hx)

theorem length_evens (r : Nat) : (evens r).length = r := by simp [evens]
theorem length_odds (r : Nat) : (odds r).length = r := by simp [odds]
theorem length_noneMid (r : Nat) : (noneMid r).length = r-1 := by simp [noneMid]
theorem length_y_none (r : Nat) (hr : 1 ≤ r) : (y_none r).length = r+1 := by
  unfold y_none noneMid
  simp
  omega

theorem hcov_left (r : Nat) :
    ∀ i, i < 2*r+1 → i ∈ y_left r ∨ i+1 ∈ y_left r := by
  intro i hi
  by_cases h0 : i = 0
  · left
    subst i
    simp [y_left]
  · have hpar := Nat.mod_two_eq_zero_or_one i
    rcases hpar with he | ho
    · have h2 : i = 2*(i/2) := by omega
      left
      simp only [y_left, List.mem_cons]
      right
      rw [mem_evens]
      refine ⟨i/2 - 1, by omega, by omega⟩
    · have h2 : i + 1 = 2*((i+1)/2) := by omega
      right
      simp only [y_left, List.mem_cons]
      right
      rw [mem_evens]
      refine ⟨(i+1)/2 - 1, by omega, by omega⟩

theorem hcov_right (r : Nat) :
    ∀ i, i < 2*r+1 → i ∈ y_right r ∨ i+1 ∈ y_right r := by
  intro i hi
  by_cases hlast : i = 2*r
  · right
    subst i
    simp [y_right]
  · have hpar := Nat.mod_two_eq_zero_or_one i
    rcases hpar with he | ho
    · right
      rw [y_right]
      apply List.mem_append_left
      rw [mem_odds]
      refine ⟨(i+1)/2, by omega, by omega⟩
    · left
      rw [y_right]
      apply List.mem_append_left
      rw [mem_odds]
      refine ⟨i/2, by omega, by omega⟩

theorem hcov_none (r : Nat) (hr : 1 ≤ r) :
    ∀ i, i < 2*r+1 → i ∈ y_none r ∨ i+1 ∈ y_none r := by
  intro i hi
  by_cases h0 : i = 0
  · right
    subst i
    simp [y_none]
  · by_cases hlast : i = 2*r
    · left
      subst i
      simp [y_none]
    · have hi1 : 1 ≤ i := by omega
      have hi2 : i ≤ 2*r - 1 := by omega
      have hpar := Nat.mod_two_eq_zero_or_one i
      rcases hpar with he | ho
      · right
        simp only [y_none, List.mem_cons]
        right
        right
        rw [mem_noneMid]
        refine ⟨(i+1)/2 - 1, by omega, by omega⟩
      · by_cases h1 : i = 1
        · left
          subst i
          simp [y_none]
        · left
          simp only [y_none, List.mem_cons]
          right
          right
          rw [mem_noneMid]
          refine ⟨i/2 - 1, by omega, by omega⟩

def coverLeft (r : Nat) : PathCover :=
  { r := r, y := y_left r, hnd := y_left_nodup r, hcov := hcov_left r }

def coverRight (r : Nat) : PathCover :=
  { r := r, y := y_right r, hnd := y_right_nodup r, hcov := hcov_right r }

def coverNone (r : Nat) (hr : 1 ≤ r) : PathCover :=
  { r := r, y := y_none r, hnd := y_none_nodup r hr, hcov := hcov_none r hr }

theorem Yint_left (r : Nat) : Yint r (y_left r) = evens r := by
  unfold Yint y_left
  rw [List.filter_cons_of_neg (by rw [internalF_zero r]; simp)]
  apply List.filter_eq_self.mpr
  intro a ha
  rw [mem_evens] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact internalF_true (by omega) (by omega)

theorem Yint_right (r : Nat) : Yint r (y_right r) = odds r := by
  unfold Yint y_right
  rw [List.filter_append]
  have h1 : List.filter (internalF r) (odds r) = odds r := by
    apply List.filter_eq_self.mpr
    intro a ha
    rw [mem_odds] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    exact internalF_true (by omega) (by omega)
  have h2 : List.filter (internalF r) [2*r+1] = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    rw [List.mem_singleton] at ha
    subst a
    rw [internalF_last r]
    simp
  rw [h1, h2, List.append_nil]

theorem Yint_none (r : Nat) (hr : 1 ≤ r) : Yint r (y_none r) = y_none r := by
  unfold Yint y_none
  apply List.filter_eq_self.mpr
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact internalF_true (by omega) (by omega)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact internalF_true (by omega) (by omega)
  rw [mem_noneMid] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact internalF_true (by omega) (by omega)

theorem coverLeft_c (r : Nat) : (PathCover.toCert (coverLeft r)).c = r := by
  rw [toCert_c]
  show (Yint r (y_left r)).length = r
  rw [Yint_left, length_evens]

theorem coverRight_c (r : Nat) : (PathCover.toCert (coverRight r)).c = r := by
  rw [toCert_c]
  show (Yint r (y_right r)).length = r
  rw [Yint_right, length_odds]

theorem coverNone_c (r : Nat) (hr : 1 ≤ r) : (PathCover.toCert (coverNone r hr)).c = r+1 := by
  rw [toCert_c]
  show (Yint r (y_none r)).length = r+1
  rw [Yint_none r hr, length_y_none r hr]

theorem coverLeft_left (r : Nat) : (PathCover.toCert (coverLeft r)).left = true := by
  unfold PathCover.toCert coverLeft y_left
  simp

theorem coverRight_left (r : Nat) : (PathCover.toCert (coverRight r)).left = false := by
  unfold PathCover.toCert coverRight y_right
  rw [decide_eq_false_iff_not]
  intro h
  rcases List.mem_append.mp h with h | h
  · rw [mem_odds] at h
    obtain ⟨k, hk, hk2⟩ := h
    omega
  · rw [List.mem_singleton] at h
    omega

theorem coverRight_right (r : Nat) : (PathCover.toCert (coverRight r)).right = true := by
  unfold PathCover.toCert coverRight y_right
  simp

theorem coverNone_left (r : Nat) (hr : 1 ≤ r) : (PathCover.toCert (coverNone r hr)).left = false := by
  unfold PathCover.toCert coverNone y_none
  dsimp only
  rw [decide_eq_false_iff_not]
  intro h
  rcases List.mem_cons.mp h with h | h
  · omega
  rcases List.mem_cons.mp h with h | h
  · omega
  rw [mem_noneMid] at h
  obtain ⟨k, hk, hk2⟩ := h
  omega

theorem coverNone_right (r : Nat) (hr : 1 ≤ r) : (PathCover.toCert (coverNone r hr)).right = false := by
  unfold PathCover.toCert coverNone y_none
  dsimp only
  rw [decide_eq_false_iff_not]
  intro h
  rcases List.mem_cons.mp h with h | h
  · omega
  rcases List.mem_cons.mp h with h | h
  · omega
  rw [mem_noneMid] at h
  obtain ⟨k, hk, hk2⟩ := h
  omega


theorem path_cost_left (r : Nat) :
    (∃ pc : PathCover, pc.r = r ∧ (PathCover.toCert pc).left = true ∧
      (PathCover.toCert pc).c = r) ∧
    (∀ pc : PathCover, pc.r = r → (PathCover.toCert pc).left = true →
      r ≤ (PathCover.toCert pc).c) := by
  constructor
  · exact ⟨coverLeft r, rfl, coverLeft_left r, coverLeft_c r⟩
  · intro pc hr hl
    have h := (PathCover.toCert pc).h_ge
    have hpc : (PathCover.toCert pc).r = r := hr
    rw [hpc] at h
    exact h

theorem path_cost_right (r : Nat) :
    (∃ pc : PathCover, pc.r = r ∧ (PathCover.toCert pc).left = false ∧
      (PathCover.toCert pc).right = true ∧ (PathCover.toCert pc).c = r) ∧
    (∀ pc : PathCover, pc.r = r → (PathCover.toCert pc).right = true →
      r ≤ (PathCover.toCert pc).c) := by
  constructor
  · exact ⟨coverRight r, rfl, coverRight_left r, coverRight_right r, coverRight_c r⟩
  · intro pc hr hrt
    have h := (PathCover.toCert pc).h_ge
    have hpc : (PathCover.toCert pc).r = r := hr
    rw [hpc] at h
    exact h

theorem path_cost_none (r : Nat) (hr : 1 ≤ r) :
    (∃ pc : PathCover, pc.r = r ∧ (PathCover.toCert pc).left = false ∧
      (PathCover.toCert pc).right = false ∧ (PathCover.toCert pc).c = r+1) ∧
    (∀ pc : PathCover, pc.r = r → (PathCover.toCert pc).left = false →
      (PathCover.toCert pc).right = false → r+1 ≤ (PathCover.toCert pc).c) := by
  constructor
  · exact ⟨coverNone r hr, rfl, coverNone_left r hr, coverNone_right r hr, coverNone_c r hr⟩
  · intro pc hrp hl hrt
    have h := (PathCover.toCert pc).h_extra ⟨hl, hrt⟩
    have hpc : (PathCover.toCert pc).r = r := hrp
    rw [hpc] at h
    exact h

/-- 一条原边（端点 u,v）及其路径覆盖，并记录端点是否属于全局原顶点集 X。 -/
structure PathInstance (X : List Nat) where
  pc : PathCover
  u : Nat
  v : Nat
  hu : decide (u ∈ X) = decide (0 ∈ pc.y)
  hv : decide (v ∈ X) = decide (2*pc.r+1 ∈ pc.y)

def PathInstance.toCert {X : List Nat} (pi : PathInstance X) : EdgeCert :=
  { u := pi.u
    v := pi.v
    r := pi.pc.r
    c := (Yint pi.pc.r pi.pc.y).length
    left := decide (pi.u ∈ X)
    right := decide (pi.v ∈ X)
    h_ge := path_internal_ge pi.pc.r pi.pc.y pi.pc.hnd pi.pc.hcov
    h_extra := by
      intro h
      obtain ⟨hl, hr⟩ := h
      have h0 : 0 ∉ pi.pc.y := by
        have hd : decide (0 ∈ pi.pc.y) = false := by
          rw [← pi.hu]
          exact hl
        exact of_decide_eq_false hd
      have hlast : 2*pi.pc.r+1 ∉ pi.pc.y := by
        have hd : decide (2*pi.pc.r+1 ∈ pi.pc.y) = false := by
          rw [← pi.hv]
          exact hr
        exact of_decide_eq_false hd
      exact path_internal_ge_endpoints pi.pc.r pi.pc.y pi.pc.hnd pi.pc.hcov h0 hlast }

def certsOf {X : List Nat} (P : List (PathInstance X)) : List EdgeCert :=
  P.map (fun pi => pi.toCert)

theorem certsOf_flags {X : List Nat} (P : List (PathInstance X)) :
    ∀ c, c ∈ certsOf P →
      (c.left = false ↔ c.u ∉ X) ∧ (c.right = false ↔ c.v ∉ X) := by
  intro c hc
  rw [certsOf] at hc
  rcases List.mem_map.mp hc with ⟨pi, hp, rfl⟩
  unfold PathInstance.toCert
  exact ⟨decide_eq_false_iff_not, decide_eq_false_iff_not⟩

/-- 路径族版本的 §6.1 反向解码：给定各边路径覆盖与全局 X，
若 `|X| + Σc ≤ Σr + k`，则存在原图顶点覆盖 X'，`|X'| ≤ k`。 -/
theorem family_reverse_decode {X : List Nat} (P : List (PathInstance X)) (k : Nat)
    (hbudget : X.length + ((certsOf P).map (fun c => c.c)).sum ≤
      ((certsOf P).map (fun c => c.r)).sum + k) :
    ∃ X' : List Nat, IsVC ((certsOf P).map edgeOf) X' ∧ X'.length ≤ k :=
  reverse_decode (certsOf P) X k (certsOf_flags P) hbudget

/-- 由求和下界得到的等价表述：`|X| + #(两端都未选) ≤ k` 时同样可解码。 -/
theorem family_decode_of_uncovered {X : List Nat} (P : List (PathInstance X)) (k : Nat)
    (hbudget : X.length + (uncoveredC (certsOf P)).length ≤ k) :
    ∃ X' : List Nat, IsVC ((certsOf P).map edgeOf) X' ∧ X'.length ≤ k := by
  refine ⟨repair (certsOf P) X, repair_cover (certsOf P) X (certsOf_flags P), ?_⟩
  rw [repair_length]
  exact hbudget

def y_both (r : Nat) : List Nat := 0 :: (2*r+1) :: evens r

theorem last_not_mem_left (r : Nat) : 2*r+1 ∉ y_left r := by
  unfold y_left
  intro h
  rcases List.mem_cons.mp h with h | h
  · omega
  · rw [mem_evens] at h
    obtain ⟨k, hk, hk2⟩ := h
    omega

theorem zero_not_mem_right (r : Nat) : 0 ∉ y_right r := by
  unfold y_right
  intro h
  rcases List.mem_append.mp h with h | h
  · rw [mem_odds] at h
    obtain ⟨k, hk, hk2⟩ := h
    omega
  · rw [List.mem_singleton] at h
    omega

theorem y_both_nodup (r : Nat) : (y_both r).Nodup := by
  unfold y_both
  have h0 : 0 ∉ ((2*r+1) :: evens r) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · omega
    · rw [mem_evens] at h
      obtain ⟨k, hk, hk2⟩ := h
      omega
  have hlast : 2*r+1 ∉ evens r := by
    intro h
    rw [mem_evens] at h
    obtain ⟨k, hk, hk2⟩ := h
    omega
  apply List.pairwise_cons.mpr
  refine ⟨?_, ?_⟩
  · intro x hx h0x
    exact h0 (h0x.symm ▸ hx)
  · apply List.pairwise_cons.mpr
    refine ⟨?_, evens_nodup r⟩
    intro x hx hlx
    exact hlast (hlx.symm ▸ hx)

theorem hcov_both (r : Nat) :
    ∀ i, i < 2*r+1 → i ∈ y_both r ∨ i+1 ∈ y_both r := by
  intro i hi
  by_cases h0 : i = 0
  · left
    subst i
    simp [y_both]
  · have hpar := Nat.mod_two_eq_zero_or_one i
    rcases hpar with he | ho
    · have h2 : i = 2*(i/2) := by omega
      left
      simp only [y_both, List.mem_cons]
      right
      right
      rw [mem_evens]
      refine ⟨i/2 - 1, by omega, by omega⟩
    · have h2 : i + 1 = 2*((i+1)/2) := by omega
      right
      simp only [y_both, List.mem_cons]
      right
      right
      rw [mem_evens]
      refine ⟨(i+1)/2 - 1, by omega, by omega⟩

theorem Yint_both (r : Nat) : Yint r (y_both r) = evens r := by
  unfold Yint y_both
  rw [List.filter_cons_of_neg (by rw [internalF_zero r]; simp)]
  rw [List.filter_cons_of_neg (by rw [internalF_last r]; simp)]
  apply List.filter_eq_self.mpr
  intro a ha
  rw [mem_evens] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact internalF_true (by omega) (by omega)

def coverBoth (r : Nat) : PathCover :=
  { r := r, y := y_both r, hnd := y_both_nodup r, hcov := hcov_both r }

theorem coverBoth_c (r : Nat) : (PathCover.toCert (coverBoth r)).c = r := by
  rw [toCert_c]
  show (Yint r (y_both r)).length = r
  rw [Yint_both, length_evens]

theorem coverBoth_left (r : Nat) : (PathCover.toCert (coverBoth r)).left = true := by
  unfold PathCover.toCert coverBoth y_both
  simp

theorem coverBoth_right (r : Nat) : (PathCover.toCert (coverBoth r)).right = true := by
  unfold PathCover.toCert coverBoth y_both
  simp

structure EdgeSpec where
  u : Nat
  v : Nat
  r : Nat

noncomputable def PathInstance.ofVC (s : EdgeSpec) (X : List Nat)
    (hvc : s.u ∈ X ∨ s.v ∈ X) : PathInstance X :=
  if hu : s.u ∈ X then
    if hv : s.v ∈ X then
      { pc := coverBoth s.r
        u := s.u
        v := s.v
        hu := by
          have hx : decide (s.u ∈ X) = true := (decide_eq_true_iff).mpr hu
          have hy : decide (0 ∈ y_both s.r) = true := by simp [y_both]
          rw [hx]
          change true = decide (0 ∈ y_both s.r)
          exact hy.symm
        hv := by
          have hx : decide (s.v ∈ X) = true := (decide_eq_true_iff).mpr hv
          have hy : decide (2*s.r+1 ∈ y_both s.r) = true := by simp [y_both]
          rw [hx]
          change true = decide (2*s.r+1 ∈ y_both s.r)
          exact hy.symm }
    else
      { pc := coverLeft s.r
        u := s.u
        v := s.v
        hu := by
          have hx : decide (s.u ∈ X) = true := (decide_eq_true_iff).mpr hu
          have hy : decide (0 ∈ y_left s.r) = true := by simp [y_left]
          rw [hx]
          change true = decide (0 ∈ y_left s.r)
          exact hy.symm
        hv := by
          have hx : decide (s.v ∈ X) = false := (decide_eq_false_iff_not).mpr hv
          have hy : decide (2*s.r+1 ∈ y_left s.r) = false := by
            rw [decide_eq_false_iff_not]
            exact last_not_mem_left s.r
          rw [hx]
          change false = decide (2*s.r+1 ∈ y_left s.r)
          exact hy.symm }
  else
    { pc := coverRight s.r
      u := s.u
      v := s.v
      hu := by
        have hx : decide (s.u ∈ X) = false := (decide_eq_false_iff_not).mpr hu
        have hy : decide (0 ∈ y_right s.r) = false := by
          rw [decide_eq_false_iff_not]
          exact zero_not_mem_right s.r
        rw [hx]
        change false = decide (0 ∈ y_right s.r)
        exact hy.symm
      hv := by
        have hvx : s.v ∈ X := by
          rcases hvc with h | h
          · exact absurd h hu
          · exact h
        have hx : decide (s.v ∈ X) = true := (decide_eq_true_iff).mpr hvx
        have hy : decide (2*s.r+1 ∈ y_right s.r) = true := by
          unfold y_right
          simp
        rw [hx]
        change true = decide (2*s.r+1 ∈ y_right s.r)
        exact hy.symm }

theorem ofVC_c (s : EdgeSpec) (X : List Nat) (hvc : s.u ∈ X ∨ s.v ∈ X) :
    (PathInstance.toCert (PathInstance.ofVC s X hvc)).c = s.r := by
  unfold PathInstance.ofVC
  split
  · split
    · exact coverBoth_c s.r
    · exact coverLeft_c s.r
  · exact coverRight_c s.r

noncomputable def familyOfVC : (specs : List EdgeSpec) → (X : List Nat) →
    (∀ s, s ∈ specs → s.u ∈ X ∨ s.v ∈ X) → List (PathInstance X)
  | [], _, _ => []
  | s :: rest, X, h =>
      PathInstance.ofVC s X (h s (by simp)) ::
        familyOfVC rest X (fun t ht => h t (by simp [ht]))

theorem familyOfVC_costs :
    ∀ (specs : List EdgeSpec) (X : List Nat)
      (h : ∀ s, s ∈ specs → s.u ∈ X ∨ s.v ∈ X),
      ((certsOf (familyOfVC specs X h)).map (fun c => c.c)).sum =
        (specs.map (fun s => s.r)).sum
  | [], X, h => by simp [familyOfVC, certsOf]
  | s :: rest, X, h => by
      have hrec := familyOfVC_costs rest X (fun t ht => h t (by simp [ht]))
      show (PathInstance.toCert (PathInstance.ofVC s X (h s (by simp)))).c +
          ((certsOf (familyOfVC rest X (fun t ht => h t (by simp [ht])))).map
            (fun c => c.c)).sum =
        s.r + (rest.map (fun s => s.r)).sum
      rw [ofVC_c, hrec]

theorem ofVC_edge (s : EdgeSpec) (X : List Nat) (hvc : s.u ∈ X ∨ s.v ∈ X) :
    edgeOf (PathInstance.toCert (PathInstance.ofVC s X hvc)) = (s.u, s.v) := by
  unfold PathInstance.ofVC
  split
  · split <;> rfl
  · rfl

theorem familyOfVC_edges :
    ∀ (specs : List EdgeSpec) (X : List Nat)
      (h : ∀ s, s ∈ specs → s.u ∈ X ∨ s.v ∈ X),
      ((certsOf (familyOfVC specs X h)).map edgeOf) =
        specs.map (fun s => (s.u, s.v))
  | [], X, h => by simp [familyOfVC, certsOf]
  | s :: rest, X, h => by
      have hrec := familyOfVC_edges rest X (fun t ht => h t (by simp [ht]))
      show edgeOf (PathInstance.toCert (PathInstance.ofVC s X (h s (by simp)))) ::
          ((certsOf (familyOfVC rest X (fun t ht => h t (by simp [ht])))).map edgeOf) =
        (s.u, s.v) :: (rest.map (fun s => (s.u, s.v)))
      rw [ofVC_edge, hrec]

theorem ofVC_r (s : EdgeSpec) (X : List Nat) (hvc : s.u ∈ X ∨ s.v ∈ X) :
    (PathInstance.toCert (PathInstance.ofVC s X hvc)).r = s.r := by
  unfold PathInstance.ofVC
  split
  · split <;> rfl
  · rfl

theorem familyOfVC_rs :
    ∀ (specs : List EdgeSpec) (X : List Nat)
      (h : ∀ s, s ∈ specs → s.u ∈ X ∨ s.v ∈ X),
      ((certsOf (familyOfVC specs X h)).map (fun c => c.r)).sum =
        (specs.map (fun s => s.r)).sum
  | [], X, h => by simp [familyOfVC, certsOf]
  | s :: rest, X, h => by
      have hrec := familyOfVC_rs rest X (fun t ht => h t (by simp [ht]))
      show (PathInstance.toCert (PathInstance.ofVC s X (h s (by simp)))).r +
          ((certsOf (familyOfVC rest X (fun t ht => h t (by simp [ht])))).map
            (fun c => c.r)).sum =
        s.r + (rest.map (fun s => s.r)).sum
      rw [ofVC_r, hrec]

theorem familyOfVC_budget (specs : List EdgeSpec) (X : List Nat)
    (h : ∀ s, s ∈ specs → s.u ∈ X ∨ s.v ∈ X) (k : Nat) (hX : X.length ≤ k) :
    X.length + ((certsOf (familyOfVC specs X h)).map (fun c => c.c)).sum ≤
      (specs.map (fun s => s.r)).sum + k := by
  rw [familyOfVC_costs]
  omega

/-- §6 的预算等价（构造版）：原图存在 ≤k 的顶点覆盖，
当且仅当存在原顶点集合 X 及由 X 构造的细分族，其选择数不超过 R+k。 -/
theorem subdivision_budget_iff (specs : List EdgeSpec) (k : Nat) :
    (∃ X' : List Nat,
      IsVC (specs.map (fun s => (s.u, s.v))) X' ∧ X'.length ≤ k) ↔
    (∃ (X : List Nat) (h : ∀ s, s ∈ specs → s.u ∈ X ∨ s.v ∈ X),
      X.length + ((certsOf (familyOfVC specs X h)).map (fun c => c.c)).sum ≤
        (specs.map (fun s => s.r)).sum + k) := by
  constructor
  · rintro ⟨X', hvc, hlen⟩
    have h : ∀ s, s ∈ specs → s.u ∈ X' ∨ s.v ∈ X' := by
      intro s hs
      exact hvc (s.u, s.v) (List.mem_map.mpr ⟨s, hs, rfl⟩)
    exact ⟨X', h, by rw [familyOfVC_costs]; omega⟩
  · rintro ⟨X, h, hbudget⟩
    have hbudget' : X.length +
        ((certsOf (familyOfVC specs X h)).map (fun c => c.c)).sum ≤
        ((certsOf (familyOfVC specs X h)).map (fun c => c.r)).sum + k := by
      have hc := familyOfVC_costs specs X h
      have hr := familyOfVC_rs specs X h
      omega
    have hP := family_reverse_decode (familyOfVC specs X h) k hbudget'
    obtain ⟨X', hvc, hlen⟩ := hP
    refine ⟨X', ?_, hlen⟩
    rw [← familyOfVC_edges specs X h]
    exact hvc

inductive Edge where
  | h (x y : Int) : Edge
  | v (x y : Int) : Edge

def boxEdgeH (p : Point) (x y : Int) : Prop :=
  let X := 2*p.1 + p.2
  let Y := 2*p.2
  (x = X ∧ y = Y) ∨ (x = X+1 ∧ y = Y) ∨ (x = X ∧ y = Y+2) ∨ (x = X+1 ∧ y = Y+2)

def boxEdgeV (p : Point) (x y : Int) : Prop :=
  let X := 2*p.1 + p.2
  let Y := 2*p.2
  (x = X ∧ y = Y) ∨ (x = X ∧ y = Y+1) ∨ (x = X+2 ∧ y = Y) ∨ (x = X+2 ∧ y = Y+1)

def boxEdge (p : Point) : Edge → Prop
  | Edge.h x y => boxEdgeH p x y
  | Edge.v x y => boxEdgeV p x y

def e0 (p : Point) : Edge := Edge.h (2*p.1+p.2) (2*p.2)
def e1 (p : Point) : Edge := Edge.h (2*p.1+p.2+1) (2*p.2)
def e2 (p : Point) : Edge := Edge.h (2*p.1+p.2) (2*p.2+2)
def e3 (p : Point) : Edge := Edge.h (2*p.1+p.2+1) (2*p.2+2)
def e4 (p : Point) : Edge := Edge.v (2*p.1+p.2) (2*p.2)
def e5 (p : Point) : Edge := Edge.v (2*p.1+p.2) (2*p.2+1)
def e6 (p : Point) : Edge := Edge.v (2*p.1+p.2+2) (2*p.2)
def e7 (p : Point) : Edge := Edge.v (2*p.1+p.2+2) (2*p.2+1)

theorem boxEdge_e0 (p : Point) : boxEdge p (e0 p) := by simp [boxEdge, boxEdgeH, e0]
theorem boxEdge_e1 (p : Point) : boxEdge p (e1 p) := by simp [boxEdge, boxEdgeH, e1]
theorem boxEdge_e2 (p : Point) : boxEdge p (e2 p) := by simp [boxEdge, boxEdgeH, e2]
theorem boxEdge_e3 (p : Point) : boxEdge p (e3 p) := by simp [boxEdge, boxEdgeH, e3]
theorem boxEdge_e4 (p : Point) : boxEdge p (e4 p) := by simp [boxEdge, boxEdgeV, e4]
theorem boxEdge_e5 (p : Point) : boxEdge p (e5 p) := by simp [boxEdge, boxEdgeV, e5]
theorem boxEdge_e6 (p : Point) : boxEdge p (e6 p) := by simp [boxEdge, boxEdgeV, e6]
theorem boxEdge_e7 (p : Point) : boxEdge p (e7 p) := by simp [boxEdge, boxEdgeV, e7]

theorem owner_e0 (p r : Point) :
    boxEdge r (e0 p) ↔ r = p ∨ r = (p.1, p.2-1) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := r
  change boxEdge (a,b) (Edge.h (2*i+j) (2*j)) ↔ (a,b) = (i,j) ∨ (a,b) = (i,j-1)
  simp only [boxEdge]
  constructor
  · intro h
    simp only [boxEdgeH] at h
    rcases h with h|h|h|h
    <;> first | (left; ext <;> omega) | (right; ext <;> omega) | (exfalso; omega)
  · rintro (h|h)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)

theorem owner_e1 (p r : Point) :
    boxEdge r (e1 p) ↔ r = p ∨ r = (p.1+1, p.2-1) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := r
  change boxEdge (a,b) (Edge.h (2*i+j+1) (2*j)) ↔ (a,b) = (i,j) ∨ (a,b) = (i+1,j-1)
  simp only [boxEdge]
  constructor
  · intro h
    simp only [boxEdgeH] at h
    rcases h with h|h|h|h
    <;> first | (left; ext <;> omega) | (right; ext <;> omega) | (exfalso; omega)
  · rintro (h|h)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)

theorem owner_e2 (p r : Point) :
    boxEdge r (e2 p) ↔ r = p ∨ r = (p.1-1, p.2+1) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := r
  change boxEdge (a,b) (Edge.h (2*i+j) (2*j+2)) ↔ (a,b) = (i,j) ∨ (a,b) = (i-1,j+1)
  simp only [boxEdge]
  constructor
  · intro h
    simp only [boxEdgeH] at h
    rcases h with h|h|h|h
    <;> first | (left; ext <;> omega) | (right; ext <;> omega) | (exfalso; omega)
  · rintro (h|h)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)

theorem owner_e3 (p r : Point) :
    boxEdge r (e3 p) ↔ r = p ∨ r = (p.1, p.2+1) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := r
  change boxEdge (a,b) (Edge.h (2*i+j+1) (2*j+2)) ↔ (a,b) = (i,j) ∨ (a,b) = (i,j+1)
  simp only [boxEdge]
  constructor
  · intro h
    simp only [boxEdgeH] at h
    rcases h with h|h|h|h
    <;> first | (left; ext <;> omega) | (right; ext <;> omega) | (exfalso; omega)
  · rintro (h|h)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)

theorem owner_e4 (p r : Point) :
    boxEdge r (e4 p) ↔ r = p ∨ r = (p.1-1, p.2) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := r
  change boxEdge (a,b) (Edge.v (2*i+j) (2*j)) ↔ (a,b) = (i,j) ∨ (a,b) = (i-1,j)
  simp only [boxEdge]
  constructor
  · intro h
    simp only [boxEdgeV] at h
    rcases h with h|h|h|h
    <;> first | (left; ext <;> omega) | (right; ext <;> omega) | (exfalso; omega)
  · rintro (h|h)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)

theorem owner_e5 (p r : Point) :
    boxEdge r (e5 p) ↔ r = p ∨ r = (p.1-1, p.2) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := r
  change boxEdge (a,b) (Edge.v (2*i+j) (2*j+1)) ↔ (a,b) = (i,j) ∨ (a,b) = (i-1,j)
  simp only [boxEdge]
  constructor
  · intro h
    simp only [boxEdgeV] at h
    rcases h with h|h|h|h
    <;> first | (left; ext <;> omega) | (right; ext <;> omega) | (exfalso; omega)
  · rintro (h|h)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)

theorem owner_e6 (p r : Point) :
    boxEdge r (e6 p) ↔ r = p ∨ r = (p.1+1, p.2) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := r
  change boxEdge (a,b) (Edge.v (2*i+j+2) (2*j)) ↔ (a,b) = (i,j) ∨ (a,b) = (i+1,j)
  simp only [boxEdge]
  constructor
  · intro h
    simp only [boxEdgeV] at h
    rcases h with h|h|h|h
    <;> first | (left; ext <;> omega) | (right; ext <;> omega) | (exfalso; omega)
  · rintro (h|h)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)

theorem owner_e7 (p r : Point) :
    boxEdge r (e7 p) ↔ r = p ∨ r = (p.1+1, p.2) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := r
  change boxEdge (a,b) (Edge.v (2*i+j+2) (2*j+1)) ↔ (a,b) = (i,j) ∨ (a,b) = (i+1,j)
  simp only [boxEdge]
  constructor
  · intro h
    simp only [boxEdgeV] at h
    rcases h with h|h|h|h
    <;> first | (left; ext <;> omega) | (right; ext <;> omega) | (exfalso; omega)
  · rintro (h|h)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)
    · rw [h]; first | (left; refine ⟨?_, ?_⟩ <;> omega) | (right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; left; refine ⟨?_, ?_⟩ <;> omega) | (right; right; right; refine ⟨?_, ?_⟩ <;> omega)


def neighbor (p q : Point) : Prop :=
  q = (p.1+1, p.2) ∨ q = (p.1, p.2+1) ∨ q = (p.1-1, p.2+1) ∨
  q = (p.1-1, p.2) ∨ q = (p.1, p.2-1) ∨ q = (p.1+1, p.2-1)

theorem neighbor_right (p : Point) : neighbor p (p.1+1, p.2) := by simp [neighbor]
theorem neighbor_up (p : Point) : neighbor p (p.1, p.2+1) := by simp [neighbor]
theorem neighbor_upleft (p : Point) : neighbor p (p.1-1, p.2+1) := by simp [neighbor]
theorem neighbor_left (p : Point) : neighbor p (p.1-1, p.2) := by simp [neighbor]
theorem neighbor_down (p : Point) : neighbor p (p.1, p.2-1) := by simp [neighbor]
theorem neighbor_downright (p : Point) : neighbor p (p.1+1, p.2-1) := by simp [neighbor]

def inGS (S : Point → Prop) (e : Edge) : Prop := ∃ p, S p ∧ boxEdge p e

def boundaryCovered (S : Point → Prop) (p : Point) : Prop :=
  inGS S (e0 p) ∧ inGS S (e1 p) ∧ inGS S (e2 p) ∧ inGS S (e3 p) ∧
  inGS S (e4 p) ∧ inGS S (e5 p) ∧ inGS S (e6 p) ∧ inGS S (e7 p)

theorem boundary_covered_iff (S : Point → Prop) (p : Point) :
    boundaryCovered S p ↔ S p ∨ (∀ q, neighbor p q → S q) := by
  constructor
  · intro h
    by_cases hp : S p
    · exact Or.inl hp
    · right
      intro q hq
      rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
      rcases hq with hq|hq|hq|hq|hq|hq
      · obtain ⟨r, hrS, hre⟩ := h6
        rcases (owner_e6 p r).mp hre with rfl | rfl
        · exact absurd hrS hp
        · subst q; exact hrS
      · obtain ⟨r, hrS, hre⟩ := h3
        rcases (owner_e3 p r).mp hre with rfl | rfl
        · exact absurd hrS hp
        · subst q; exact hrS
      · obtain ⟨r, hrS, hre⟩ := h2
        rcases (owner_e2 p r).mp hre with rfl | rfl
        · exact absurd hrS hp
        · subst q; exact hrS
      · obtain ⟨r, hrS, hre⟩ := h4
        rcases (owner_e4 p r).mp hre with rfl | rfl
        · exact absurd hrS hp
        · subst q; exact hrS
      · obtain ⟨r, hrS, hre⟩ := h0
        rcases (owner_e0 p r).mp hre with rfl | rfl
        · exact absurd hrS hp
        · subst q; exact hrS
      · obtain ⟨r, hrS, hre⟩ := h1
        rcases (owner_e1 p r).mp hre with rfl | rfl
        · exact absurd hrS hp
        · subst q; exact hrS
  · intro h
    rcases h with hp | hn
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨p, hp, boxEdge_e0 p⟩
      · exact ⟨p, hp, boxEdge_e1 p⟩
      · exact ⟨p, hp, boxEdge_e2 p⟩
      · exact ⟨p, hp, boxEdge_e3 p⟩
      · exact ⟨p, hp, boxEdge_e4 p⟩
      · exact ⟨p, hp, boxEdge_e5 p⟩
      · exact ⟨p, hp, boxEdge_e6 p⟩
      · exact ⟨p, hp, boxEdge_e7 p⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨(p.1, p.2-1), hn _ (neighbor_down p), (owner_e0 p _).mpr (Or.inr rfl)⟩
      · exact ⟨(p.1+1, p.2-1), hn _ (neighbor_downright p), (owner_e1 p _).mpr (Or.inr rfl)⟩
      · exact ⟨(p.1-1, p.2+1), hn _ (neighbor_upleft p), (owner_e2 p _).mpr (Or.inr rfl)⟩
      · exact ⟨(p.1, p.2+1), hn _ (neighbor_up p), (owner_e3 p _).mpr (Or.inr rfl)⟩
      · exact ⟨(p.1-1, p.2), hn _ (neighbor_left p), (owner_e4 p _).mpr (Or.inr rfl)⟩
      · exact ⟨(p.1-1, p.2), hn _ (neighbor_left p), (owner_e5 p _).mpr (Or.inr rfl)⟩
      · exact ⟨(p.1+1, p.2), hn _ (neighbor_right p), (owner_e6 p _).mpr (Or.inr rfl)⟩
      · exact ⟨(p.1+1, p.2), hn _ (neighbor_right p), (owner_e7 p _).mpr (Or.inr rfl)⟩

/-! ## 引理 1 的候选集 C、强制集 F 与残余集 U -/

/-- 候选集 C = S ∪ {p ∉ S : N(p) ⊆ S}。 -/
def Cset (S : Point → Prop) (p : Point) : Prop :=
  S p ∨ (¬ S p ∧ ∀ q, neighbor p q → S q)

/-- 强制集 F = {p ∈ C : N(p) ⊄ C}。 -/
def Fset (S : Point → Prop) (p : Point) : Prop :=
  Cset S p ∧ ¬ (∀ q, neighbor p q → Cset S q)

/-- 残余集 U = C \ F。 -/
def Uset (S : Point → Prop) (p : Point) : Prop :=
  Cset S p ∧ ∀ q, neighbor p q → Cset S q

/-- 引理 1 第一半：B_p 的边界被 G_S 覆盖，当且仅当 p 属于候选集 C。 -/
theorem legal_iff_candidate (S : Point → Prop) (p : Point) :
    boundaryCovered S p ↔ Cset S p := by
  rw [boundary_covered_iff]
  constructor
  · rintro (hp | hn)
    · exact Or.inl hp
    · by_cases hp : S p
      · exact Or.inl hp
      · exact Or.inr ⟨hp, hn⟩
  · rintro (hp | ⟨-, hn⟩)
    · exact Or.inl hp
    · exact Or.inr hn

theorem boxEdge_disj (p : Point) (e : Edge) :
    boxEdge p e ↔
      e = e0 p ∨ e = e1 p ∨ e = e2 p ∨ e = e3 p ∨
      e = e4 p ∨ e = e5 p ∨ e = e6 p ∨ e = e7 p := by
  cases e with
  | h x y =>
      simp [boxEdge, boxEdgeH, e0, e1, e2, e3, e4, e5, e6, e7]
  | v x y =>
      simp [boxEdge, boxEdgeV, e0, e1, e2, e3, e4, e5, e6, e7]

theorem Fset_implies_S (S : Point → Prop) (p : Point) (h : Fset S p) : S p := by
  rcases h with ⟨hC, hnot⟩
  by_cases hp : S p
  · exact hp
  · exfalso
    apply hnot
    intro q hq
    rcases hC with hp' | ⟨_, hn⟩
    · exact absurd hp' hp
    · exact Or.inl (hn q hq)

theorem Cset_cases (S : Point → Prop) (p : Point) (h : Cset S p) :
    Fset S p ∨ Uset S p := by
  by_cases hN : ∀ q, neighbor p q → Cset S q
  · exact Or.inr ⟨h, hN⟩
  · exact Or.inl ⟨h, hN⟩

theorem Cset_legal_edge (S : Point → Prop) (p : Point) (e : Edge)
    (hC : Cset S p) (he : boxEdge p e) : inGS S e := by
  have hb : boundaryCovered S p := by
    apply (boundary_covered_iff S p).mpr
    rcases hC with hp | ⟨hp, hn⟩
    · exact Or.inl hp
    · exact Or.inr hn
  rcases hb with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  rcases (boxEdge_disj p e).mp he with h|h|h|h|h|h|h|h
  · rw [h]; exact h0
  · rw [h]; exact h1
  · rw [h]; exact h2
  · rw [h]; exact h3
  · rw [h]; exact h4
  · rw [h]; exact h5
  · rw [h]; exact h6
  · rw [h]; exact h7

theorem edge_owner_other (p : Point) (e : Edge) (he : boxEdge p e) :
    ∃ q, neighbor p q ∧ boxEdge q e ∧ ∀ r, boxEdge r e → r = p ∨ r = q := by
  rcases (boxEdge_disj p e).mp he with h|h|h|h|h|h|h|h
  · refine ⟨(p.1, p.2-1), neighbor_down p, ?_, ?_⟩
    · rw [h]; exact (owner_e0 p _).mpr (Or.inr rfl)
    · intro r hr; rw [h] at hr; exact (owner_e0 p r).mp hr
  · refine ⟨(p.1+1, p.2-1), neighbor_downright p, ?_, ?_⟩
    · rw [h]; exact (owner_e1 p _).mpr (Or.inr rfl)
    · intro r hr; rw [h] at hr; exact (owner_e1 p r).mp hr
  · refine ⟨(p.1-1, p.2+1), neighbor_upleft p, ?_, ?_⟩
    · rw [h]; exact (owner_e2 p _).mpr (Or.inr rfl)
    · intro r hr; rw [h] at hr; exact (owner_e2 p r).mp hr
  · refine ⟨(p.1, p.2+1), neighbor_up p, ?_, ?_⟩
    · rw [h]; exact (owner_e3 p _).mpr (Or.inr rfl)
    · intro r hr; rw [h] at hr; exact (owner_e3 p r).mp hr
  · refine ⟨(p.1-1, p.2), neighbor_left p, ?_, ?_⟩
    · rw [h]; exact (owner_e4 p _).mpr (Or.inr rfl)
    · intro r hr; rw [h] at hr; exact (owner_e4 p r).mp hr
  · refine ⟨(p.1-1, p.2), neighbor_left p, ?_, ?_⟩
    · rw [h]; exact (owner_e5 p _).mpr (Or.inr rfl)
    · intro r hr; rw [h] at hr; exact (owner_e5 p r).mp hr
  · refine ⟨(p.1+1, p.2), neighbor_right p, ?_, ?_⟩
    · rw [h]; exact (owner_e6 p _).mpr (Or.inr rfl)
    · intro r hr; rw [h] at hr; exact (owner_e6 p r).mp hr
  · refine ⟨(p.1+1, p.2), neighbor_right p, ?_, ?_⟩
    · rw [h]; exact (owner_e7 p _).mpr (Or.inr rfl)
    · intro r hr; rw [h] at hr; exact (owner_e7 p r).mp hr

theorem neighbor_ne (p q : Point) (h : neighbor p q) : q ≠ p := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  intro hqp
  simp only [Prod.mk.injEq] at hqp
  rcases hqp with ⟨hc,hd⟩
  simp only [neighbor, Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h
  · rcases h with ⟨h1,h2⟩; omega
  · rcases h with ⟨h1,h2⟩; omega
  · rcases h with ⟨h1,h2⟩; omega
  · rcases h with ⟨h1,h2⟩; omega
  · rcases h with ⟨h1,h2⟩; omega
  · rcases h with ⟨h1,h2⟩; omega

theorem neighbor_edge (p q : Point) (hq : neighbor p q) :
    ∃ e, boxEdge p e ∧ boxEdge q e := by
  rcases hq with hq|hq|hq|hq|hq|hq
  · refine ⟨e6 p, boxEdge_e6 p, ?_⟩
    rw [hq]; exact (owner_e6 p _).mpr (Or.inr rfl)
  · refine ⟨e3 p, boxEdge_e3 p, ?_⟩
    rw [hq]; exact (owner_e3 p _).mpr (Or.inr rfl)
  · refine ⟨e2 p, boxEdge_e2 p, ?_⟩
    rw [hq]; exact (owner_e2 p _).mpr (Or.inr rfl)
  · refine ⟨e4 p, boxEdge_e4 p, ?_⟩
    rw [hq]; exact (owner_e4 p _).mpr (Or.inr rfl)
  · refine ⟨e0 p, boxEdge_e0 p, ?_⟩
    rw [hq]; exact (owner_e0 p _).mpr (Or.inr rfl)
  · refine ⟨e1 p, boxEdge_e1 p, ?_⟩
    rw [hq]; exact (owner_e1 p _).mpr (Or.inr rfl)

theorem cover_iff_F_U (S : Point → Prop) (Z : List Point)
    (hC : ∀ p, p ∈ Z → Cset S p) :
    (∀ e, inGS S e ↔ ∃ p, p ∈ Z ∧ boxEdge p e) ↔
      (∀ p, Fset S p → p ∈ Z) ∧
      (∀ p q, Uset S p → Uset S q → neighbor p q → p ∈ Z ∨ q ∈ Z) := by
  constructor
  · intro hcov
    constructor
    · intro p hp
      rcases hp with ⟨hCp, hnotN⟩
      have hpS : S p := Fset_implies_S S p ⟨hCp, hnotN⟩
      have hex : ∃ q, neighbor p q ∧ ¬ Cset S q := by
        by_cases h : ∃ q, neighbor p q ∧ ¬ Cset S q
        · exact h
        · exfalso
          apply hnotN
          intro r hr
          by_cases hrc : Cset S r
          · exact hrc
          · exact absurd ⟨r, hr, hrc⟩ h
      obtain ⟨q, hq, hqC⟩ := hex
      obtain ⟨e, hep, heq⟩ := neighbor_edge p q hq
      obtain ⟨r, hrZ, hre⟩ := (hcov e).mp ⟨p, hpS, hep⟩
      obtain ⟨o, _, _, huniq⟩ := edge_owner_other p e hep
      have hne : q ≠ p := neighbor_ne p q hq
      have hoq : o = q := by
        rcases huniq q heq with hqp | hqo
        · exact absurd hqp hne
        · exact hqo.symm
      rcases huniq r hre with hpEq | hqEq
      · rw [hpEq] at hrZ; exact hrZ
      · exfalso; rw [hqEq, hoq] at hrZ; exact hqC (hC q hrZ)
    · intro p q hpU hqU hpq
      have hpC : Cset S p := hpU.1
      obtain ⟨e, hep, heq⟩ := neighbor_edge p q hpq
      have hin : inGS S e := by
        by_cases hpS : S p
        · exact ⟨p, hpS, hep⟩
        · have hn : ∀ r, neighbor p r → S r := by
            rcases hpC with hp' | ⟨_, hn⟩
            · exact absurd hp' hpS
            · exact hn
          exact ⟨q, hn q hpq, heq⟩
      obtain ⟨r, hrZ, hre⟩ := (hcov e).mp hin
      obtain ⟨o, _, _, huniq⟩ := edge_owner_other p e hep
      have hne : q ≠ p := neighbor_ne p q hpq
      have hoq : o = q := by
        rcases huniq q heq with hqp | hqo
        · exact absurd hqp hne
        · exact hqo.symm
      rcases huniq r hre with hpEq | hqEq
      · left; rw [hpEq] at hrZ; exact hrZ
      · right; rw [hqEq, hoq] at hrZ; exact hrZ
  · rintro ⟨hF, hU⟩
    intro e
    constructor
    · rintro ⟨r, hrS, hre⟩
      have hrC : Cset S r := Or.inl hrS
      obtain ⟨q, hq, hqe, huniq⟩ := edge_owner_other r e hre
      rcases Cset_cases S r hrC with hFr | hUr
      · exact ⟨r, hF r hFr, hre⟩
      · have hqC : Cset S q := hUr.2 q hq
        rcases Cset_cases S q hqC with hFq | hUq
        · exact ⟨q, hF q hFq, hqe⟩
        · rcases hU r q hUr hUq hq with hrZ | hqZ
          · exact ⟨r, hrZ, hre⟩
          · exact ⟨q, hqZ, hqe⟩
    · rintro ⟨z, hz, hze⟩
      exact Cset_legal_edge S z e (hC z hz) hze


theorem Fset_not_Uset (S : Point → Prop) (p : Point) : ¬ (Fset S p ∧ Uset S p) := by
  rintro ⟨⟨_, hf⟩, ⟨_, hu⟩⟩
  exact hf hu

theorem cover_of_vertex_cover (S : Point → Prop) (Flist W : List Point)
    (hFnd : Flist.Nodup) (hWnd : W.Nodup)
    (hF : ∀ p, Fset S p ↔ p ∈ Flist)
    (hWU : ∀ p, p ∈ W → Uset S p)
    (hWcov : ∀ p q, Uset S p → Uset S q → neighbor p q → p ∈ W ∨ q ∈ W) :
    ∃ Z : List Point, Z.Nodup ∧ (∀ p, p ∈ Z → Cset S p) ∧
      (∀ e, inGS S e ↔ ∃ p, p ∈ Z ∧ boxEdge p e) ∧
      Z.length = Flist.length + W.length := by
  refine ⟨Flist ++ W, ?_, ?_, ?_, ?_⟩
  · apply nodup_append_of_nodup hFnd hWnd
    intro x hx hxW
    have hxF : Fset S x := (hF x).mpr hx
    exact Fset_not_Uset S x ⟨hxF, hWU x hxW⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ((hF p).mpr hp).1
    · exact (hWU p hp).1
  · apply (cover_iff_F_U S (Flist ++ W) ?_).mpr
    · constructor
      · intro p hp
        exact (List.subset_append_left Flist W) ((hF p).mp hp)
      · intro p q hpU hqU hpq
        rcases hWcov p q hpU hqU hpq with hp | hq
        · exact Or.inl ((List.subset_append_right Flist W) hp)
        · exact Or.inr ((List.subset_append_right Flist W) hq)
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ((hF p).mpr hp).1
      · exact (hWU p hp).1
  · simp [List.length_append]

theorem vertex_cover_of_cover (S : Point → Prop) (Flist Z : List Point) (k : Nat)
    (hF : ∀ p, Fset S p ↔ p ∈ Flist)
    (hFnd : Flist.Nodup) (hZnd : Z.Nodup)
    (hZC : ∀ p, p ∈ Z → Cset S p)
    (hcov : ∀ e, inGS S e ↔ ∃ p, p ∈ Z ∧ boxEdge p e)
    (hbudget : Z.length ≤ Flist.length + k) :
    ∃ W : List Point, W.Nodup ∧ (∀ p, p ∈ W → Uset S p) ∧
      (∀ p q, Uset S p → Uset S q → neighbor p q → p ∈ W ∨ q ∈ W) ∧
      W.length ≤ k := by
  classical
  let dF : Point → Bool := fun p => decide (Fset S p)
  let W : List Point := Z.filter (fun p => ! dF p)
  have hFU := (cover_iff_F_U S Z hZC).mp hcov
  have hfilterNodup : (Z.filter (fun p => ! dF p)).Nodup :=
    List.Sublist.nodup (List.filter_sublist (p := fun p => ! dF p) (l := Z)) hZnd
  have hWnodup : W.Nodup := hfilterNodup
  have hWmem : ∀ p, p ∈ W ↔ p ∈ Z ∧ dF p = false := by
    intro p
    show p ∈ Z.filter (fun q => ! dF q) ↔ p ∈ Z ∧ dF p = false
    rw [List.mem_filter]
    constructor
    · rintro ⟨hp, hb⟩
      refine ⟨hp, ?_⟩
      cases h : dF p with
      | false => rfl
      | true => simp [h] at hb
    · rintro ⟨hp, hd⟩
      exact ⟨hp, by simp [hd]⟩
  refine ⟨W, hWnodup, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpZ, hpd⟩ := (hWmem p).mp hp
    rcases Cset_cases S p (hZC p hpZ) with hFset | hUset
    · exfalso
      have htrue : dF p = true := (decide_eq_true_iff).mpr hFset
      rw [htrue] at hpd
      exact Bool.false_ne_true hpd.symm
    · exact hUset
  · intro p q hpU hqU hpq
    rcases hFU.2 p q hpU hqU hpq with hpZ | hqZ
    · left
      apply (hWmem p).mpr
      refine ⟨hpZ, ?_⟩
      have hnf : ¬ Fset S p := fun hf => Fset_not_Uset S p ⟨hf, hpU⟩
      cases h : dF p with
      | false => rfl
      | true => exact absurd ((decide_eq_true_iff).mp h) hnf
    · right
      apply (hWmem q).mpr
      refine ⟨hqZ, ?_⟩
      have hnf : ¬ Fset S q := fun hf => Fset_not_Uset S q ⟨hf, hqU⟩
      cases h : dF q with
      | false => rfl
      | true => exact absurd ((decide_eq_true_iff).mp h) hnf
  · have hsplit := length_filter_add_compl dF Z
    have hsplit' : Z.length = (Z.filter dF).length + W.length := by
      simpa using hsplit
    have hfilterNodup2 : (Z.filter dF).Nodup :=
      List.Sublist.nodup (List.filter_sublist (p := dF) (l := Z)) hZnd
    have hsub1 : (Z.filter dF) ⊆ Flist := by
      intro x hx
      obtain ⟨_, hd⟩ := (List.mem_filter.mp hx)
      exact (hF x).mp ((decide_eq_true_iff).mp hd)
    have hsub2 : Flist ⊆ (Z.filter dF) := by
      intro x hx
      have hFx : Fset S x := (hF x).mpr hx
      have hd : dF x = true := (decide_eq_true_iff).mpr hFx
      exact List.mem_filter.mpr ⟨hFU.1 x hFx, hd⟩
    have hFeq : (Z.filter dF).length = Flist.length :=
      length_eq_of_subset_antisymm hfilterNodup2 hFnd hsub1 hsub2
    omega

theorem lemma1_budget_iff (S : Point → Prop) (Flist : List Point) (k : Nat)
    (hF : ∀ p, Fset S p ↔ p ∈ Flist) (hFnd : Flist.Nodup) :
    (∃ Z : List Point, Z.Nodup ∧ (∀ p, p ∈ Z → Cset S p) ∧
      (∀ e, inGS S e ↔ ∃ p, p ∈ Z ∧ boxEdge p e) ∧
      Z.length ≤ Flist.length + k) ↔
    (∃ W : List Point, W.Nodup ∧ (∀ p, p ∈ W → Uset S p) ∧
      (∀ p q, Uset S p → Uset S q → neighbor p q → p ∈ W ∨ q ∈ W) ∧
      W.length ≤ k) := by
  constructor
  · rintro ⟨Z, hZnd, hZC, hcov, hbudget⟩
    exact vertex_cover_of_cover S Flist Z k hF hFnd hZnd hZC hcov hbudget
  · rintro ⟨W, hWnd, hWU, hWcov, hWlen⟩
    obtain ⟨Z, hZnd, hZC, hcov, hZlen⟩ :=
      cover_of_vertex_cover S Flist W hFnd hWnd hF hWU hWcov
    exact ⟨Z, hZnd, hZC, hcov, by omega⟩

/-- 将六方向表示接到引理 1 的邻接表示。 -/
theorem allSix_iff_neighbors (S : Region) (p : Point) :
    allSix S p.1 p.2 ↔ ∀ q, neighbor p q → S q.1 q.2 := by
  constructor
  · intro h q hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2
  · intro h
    exact ⟨h _ (neighbor_right p), h _ (neighbor_up p),
      h _ (neighbor_upleft p), h _ (neighbor_left p),
      h _ (neighbor_down p), h _ (neighbor_downright p)⟩

theorem mem_implies_six_close (A : Region) (p : Point) (h : A p.1 p.2) :
    allSix (close A) p.1 p.2 := by
  simp only [allSix, close]
  simp_all

/-- 稳定性直接推出候选集没有新增点。 -/
theorem candidate_eq_close_of_stable (A : Region) (h : StableRegion A) (p : Point) :
    Cset (fun q => close A q.1 q.2) p ↔ close A p.1 p.2 := by
  constructor
  · intro hp
    rcases hp with hp | ⟨_, hn⟩
    · exact hp
    · exact Or.inl ((h p.1 p.2).mp ((allSix_iff_neighbors _ p).mpr hn))
  · exact Or.inl

/-- 稳定性直接推出残余集恰好等于路径点集。 -/
theorem residual_eq_of_stable (A : Region) (h : StableRegion A) (p : Point) :
    Uset (fun q => close A q.1 q.2) p ↔ A p.1 p.2 := by
  constructor
  · intro hp
    apply (h p.1 p.2).mp
    apply (allSix_iff_neighbors _ p).mpr
    intro q hq
    exact (candidate_eq_close_of_stable A h q).mp (hp.2 q hq)
  · intro hp
    constructor
    · exact (candidate_eq_close_of_stable A h p).mpr (Or.inl hp)
    · intro q hq
      apply (candidate_eq_close_of_stable A h q).mpr
      exact (allSix_iff_neighbors _ p).mp (mem_implies_six_close A p hp) q hq

theorem stable_of_local_regions (A : Region)
    (hclass : ∀ p : Point, ∃ T : Region, StableRegion T ∧
      ∀ q : Point, dT p q ≤ 2 → (A q.1 q.2 ↔ T q.1 q.2)) :
    StableRegion A := by
  intro x y
  exact ⟨core_of_stable_local_regions A hclass (x,y),
    mem_implies_six_close A (x,y)⟩

theorem residual_eq_of_local_regions (A : Region)
    (hclass : ∀ p : Point, ∃ T : Region, StableRegion T ∧
      ∀ q : Point, dT p q ≤ 2 → (A q.1 q.2 ↔ T q.1 q.2)) (p : Point) :
    Uset (fun q => close A q.1 q.2) p ↔ A p.1 p.2 :=
  residual_eq_of_stable A (stable_of_local_regions A hclass) p

theorem close_mono_region (A B : Region) (h : ∀ x y, A x y → B x y)
    (x y : Int) : close A x y → close B x y := by
  intro ha
  rcases ha with ha | ha | ha | ha | ha | ha | ha
  · exact Or.inl (h _ _ ha)
  · exact Or.inr (Or.inl (h _ _ ha))
  · exact Or.inr (Or.inr (Or.inl (h _ _ ha)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h _ _ ha))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h _ _ ha)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h _ _ ha))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h _ _ ha))))))

theorem allSix_close_mono (A B : Region) (h : ∀ x y, A x y → B x y)
    (x y : Int) (ha : allSix (close A) x y) : allSix (close B) x y :=
  ⟨close_mono_region A B h _ _ ha.1,
   close_mono_region A B h _ _ ha.2.1,
   close_mono_region A B h _ _ ha.2.2.1,
   close_mono_region A B h _ _ ha.2.2.2.1,
   close_mono_region A B h _ _ ha.2.2.2.2.1,
   close_mono_region A B h _ _ ha.2.2.2.2.2⟩

def finiteRay0 (a : Int) : Region := fun x y => ray0 x y ∧ x ≤ a
def finiteRay2 (b : Int) : Region := fun x y => ray2 x y ∧ y ≤ b
def finiteRay4 (c : Int) : Region := fun x y => ray4 x y ∧ -y ≤ c
def finiteBend (a b : Int) : Region := fun x y => finiteRay0 a x y ∨ finiteRay2 b x y
def finiteJunction (a b c : Int) : Region :=
  fun x y => (finiteRay0 a x y ∨ finiteRay2 b x y) ∨ finiteRay4 c x y

theorem stable_finite_segment (a : Int) : StableRegion (finiteRay0 a) := by
  intro x y
  constructor
  · intro hs
    have hshape := (stable_ray0 x y).mp
      (allSix_close_mono _ _ (fun _ _ h => h.1) x y hs)
    have hout := hs.1
    simp only [close, finiteRay0, ray0] at hout
    simp only [finiteRay0, ray0] at hshape ⊢
    omega
  · exact mem_implies_six_close _ (x,y)

theorem stable_finite_bend (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    StableRegion (finiteBend a b) := by
  intro x y
  constructor
  · intro hs
    have hsub : ∀ u v, finiteBend a b u v → ray0 u v ∨ ray2 u v := by
      intro u v h
      rcases h with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    have hshape := (stable_bend x y).mp (allSix_close_mono _ _ hsub x y hs)
    rcases hshape with hshape | hshape
    · have hout := hs.1
      simp only [close, finiteBend, finiteRay0, finiteRay2, ray0, ray2] at hout
      apply Or.inl
      simp only [finiteRay0, ray0] at hshape ⊢
      omega
    · have hout := hs.2.2.1
      simp only [close, finiteBend, finiteRay0, finiteRay2, ray0, ray2] at hout
      apply Or.inr
      simp only [finiteRay2, ray2] at hshape ⊢
      omega
  · exact mem_implies_six_close _ (x,y)

theorem stable_finite_junction (a b c : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : StableRegion (finiteJunction a b c) := by
  intro x y
  constructor
  · intro hs
    have hsub : ∀ u v, finiteJunction a b c u v → (ray0 u v ∨ ray2 u v) ∨ ray4 u v := by
      intro u v h
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl h.1)
      · exact Or.inl (Or.inr h.1)
      · exact Or.inr h.1
    have hshape := (stable_junction x y).mp (allSix_close_mono _ _ hsub x y hs)
    rcases hshape with (hshape | hshape) | hshape
    · have hout := hs.1
      simp only [close, finiteJunction, finiteRay0, finiteRay2, finiteRay4, ray0, ray2, ray4] at hout
      apply Or.inl; apply Or.inl
      simp only [finiteRay0, ray0] at hshape ⊢
      omega
    · have hout := hs.2.2.1
      simp only [close, finiteJunction, finiteRay0, finiteRay2, finiteRay4, ray0, ray2, ray4] at hout
      apply Or.inl; apply Or.inr
      simp only [finiteRay2, ray2] at hshape ⊢
      omega
    · have hout := hs.2.2.2.2.1
      simp only [close, finiteJunction, finiteRay0, finiteRay2, finiteRay4, ray0, ray2, ray4] at hout
      apply Or.inr
      simp only [finiteRay4, ray4] at hshape ⊢
      omega
  · exact mem_implies_six_close _ (x,y)


def rotateTimes : Nat → Region → Region
  | 0, T => T
  | n+1, T => rotateRegion (rotateTimes n T)

theorem stable_rotate_times (n : Nat) (T : Region) (h : StableRegion T) :
    StableRegion (rotateTimes n T) := by
  induction n with
  | zero => exact h
  | succ n ih => exact stable_rotate _ ih

def roofPair (i : Nat) : Region := fun x y =>
  roofSegment i (x,y) ∨ roofSegment (i+1) (x,y)

def roofRegion : Region := fun x y =>
  roofSegment 0 (x,y) ∨ roofSegment 1 (x,y) ∨ roofSegment 2 (x,y) ∨
  roofSegment 3 (x,y) ∨ roofSegment 4 (x,y)

theorem stable_roof_pair (i : Nat) (hi : i < 4) : StableRegion (roofPair i) := by
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · have he : roofPair 0 = translateRegion (rotateTimes 5 (finiteBend 5 15)) 15 0 := by
      funext u v
      apply propext
      simp only [roofPair, roofSegment, translateRegion, rotateTimes, rotateRegion,
        finiteBend, finiteRay0, finiteRay2, ray0, ray2]
      omega
    rw [he]
    exact stable_translate _ (stable_rotate_times 5 _
      (stable_finite_bend 5 15 (by decide) (by decide))) 15 0
  · have he : roofPair 1 = translateRegion (rotateTimes 2 (finiteBend 5 5)) 15 5 := by
      funext u v
      apply propext
      simp only [roofPair, roofSegment, translateRegion, rotateTimes, rotateRegion,
        finiteBend, finiteRay0, finiteRay2, ray0, ray2]
      omega
    rw [he]
    exact stable_translate _ (stable_rotate_times 2 _
      (stable_finite_bend 5 5 (by decide) (by decide))) 15 5
  · have he : roofPair 2 = translateRegion (rotateTimes 3 (finiteBend 5 5)) 20 5 := by
      funext u v
      apply propext
      simp only [roofPair, roofSegment, translateRegion, rotateTimes, rotateRegion,
        finiteBend, finiteRay0, finiteRay2, ray0, ray2]
      omega
    rw [he]
    exact stable_translate _ (stable_rotate_times 3 _
      (stable_finite_bend 5 5 (by decide) (by decide))) 20 5
  · have he : roofPair 3 = translateRegion (rotateTimes 0 (finiteBend 15 5)) 25 0 := by
      funext u v
      apply propext
      simp only [roofPair, roofSegment, translateRegion, rotateTimes, rotateRegion,
        finiteBend, finiteRay0, finiteRay2, ray0, ray2]
      omega
    rw [he]
    exact stable_translate _ (stable_rotate_times 0 _
      (stable_finite_bend 15 5 (by decide) (by decide))) 25 0

/-- 对实际规范绕路逐中心构造有限局部模板，无需延长线段。 -/
theorem roof_local_pair (c : Point) :
    ∃ i : Nat, i < 4 ∧ ∀ q : Point, dT c q ≤ 2 →
      (roofRegion q.1 q.2 ↔ roofPair i q.1 q.2) := by
  by_cases h0 : inBallOf (roofSegment 0) c 2
  ·
    have h2 : ¬ inBallOf (roofSegment 2) c 2 := by
      intro hh
      have := roof_visible_indices_adjacent c 0 2 (by decide) (by decide) h0 hh
      omega
    have h3 : ¬ inBallOf (roofSegment 3) c 2 := by
      intro hh
      have := roof_visible_indices_adjacent c 0 3 (by decide) (by decide) h0 hh
      omega
    have h4 : ¬ inBallOf (roofSegment 4) c 2 := by
      intro hh
      have := roof_visible_indices_adjacent c 0 4 (by decide) (by decide) h0 hh
      omega
    refine ⟨0, by decide, ?_⟩
    intro q hd
    constructor
    · intro hq
      rcases hq with hq | hq | hq | hq | hq
      · exact Or.inl hq
      · exact Or.inr hq
      · exact False.elim (h2 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
      · exact False.elim (h3 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
      · exact False.elim (h4 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
    · intro hq
      rcases hq with hq | hq
      · exact Or.inl (hq)
      · exact Or.inr (Or.inl (hq))
  ·
    by_cases h1 : inBallOf (roofSegment 1) c 2
    ·
      have h3 : ¬ inBallOf (roofSegment 3) c 2 := by
        intro hh
        have := roof_visible_indices_adjacent c 1 3 (by decide) (by decide) h1 hh
        omega
      have h4 : ¬ inBallOf (roofSegment 4) c 2 := by
        intro hh
        have := roof_visible_indices_adjacent c 1 4 (by decide) (by decide) h1 hh
        omega
      refine ⟨1, by decide, ?_⟩
      intro q hd
      constructor
      · intro hq
        rcases hq with hq | hq | hq | hq | hq
        · exact False.elim (h0 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
        · exact Or.inl hq
        · exact Or.inr hq
        · exact False.elim (h3 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
        · exact False.elim (h4 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
      · intro hq
        rcases hq with hq | hq
        · exact Or.inr (Or.inl (hq))
        · exact Or.inr (Or.inr (Or.inl (hq)))
    ·
      by_cases h2 : inBallOf (roofSegment 2) c 2
      ·
        have h4 : ¬ inBallOf (roofSegment 4) c 2 := by
          intro hh
          have := roof_visible_indices_adjacent c 2 4 (by decide) (by decide) h2 hh
          omega
        refine ⟨2, by decide, ?_⟩
        intro q hd
        constructor
        · intro hq
          rcases hq with hq | hq | hq | hq | hq
          · exact False.elim (h0 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
          · exact False.elim (h1 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
          · exact Or.inl hq
          · exact Or.inr hq
          · exact False.elim (h4 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
        · intro hq
          rcases hq with hq | hq
          · exact Or.inr (Or.inr (Or.inl (hq)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hq))))
      ·
        refine ⟨3, by decide, ?_⟩
        intro q hd
        constructor
        · intro hq
          rcases hq with hq | hq | hq | hq | hq
          · exact False.elim (h0 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
          · exact False.elim (h1 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
          · exact False.elim (h2 ⟨q, hq, (within_iff_dT c q 2).mpr hd⟩)
          · exact Or.inl hq
          · exact Or.inr hq
        · intro hq
          rcases hq with hq | hq
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hq))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (hq))))

theorem stable_roof_region : StableRegion roofRegion := by
  apply stable_of_local_regions
  intro c
  obtain ⟨i,hi,heq⟩ := roof_local_pair c
  exact ⟨roofPair i, stable_roof_pair i hi, heq⟩

theorem roof_residual_eq (p : Point) :
    Uset (fun q => close roofRegion q.1 q.2) p ↔ roofRegion p.1 p.2 :=
  residual_eq_of_stable roofRegion stable_roof_region p


/-- 规范绕路位于非负象限；任何偏离基线的点离起点至少 15 步。 -/
theorem roof_envelope (x y : Int) (h : roofRegion x y) :
    0 ≤ x ∧ 0 ≤ y ∧ y ≤ 5 ∧ (y=0 ∨ 15 ≤ x) := by
  simp only [roofRegion, roofSegment] at h
  omega

theorem roof_near_origin (x y : Int) (h : within (0,0) (x,y) 8) :
    roofRegion x y ↔ finiteRay0 15 x y := by
  simp only [within] at h
  simp only [roofRegion, roofSegment, finiteRay0, ray0]
  omega

/-- 三条绕路的方向分别为 0、4、2，共享原点。 -/
def roofArm (i : Nat) : Region :=
  match i with
  | 0 => roofRegion
  | 1 => fun x y => roofRegion (-x-y) x
  | 2 => fun x y => roofRegion y (-x-y)
  | _ => fun _ _ => False

def roofTripod : Region := fun x y =>
  roofArm 0 x y ∨ roofArm 1 x y ∨ roofArm 2 x y

theorem stable_roof_arm (i : Nat) (hi : i < 3) : StableRegion (roofArm i) := by
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact stable_roof_region
  · have he : roofArm 1 = rotateTimes 2 roofRegion := by
      funext x y
      simp only [roofArm, rotateTimes, rotateRegion]
      congr 1 <;> omega
    rw [he]
    exact stable_rotate_times 2 _ stable_roof_region
  · have he : roofArm 2 = rotateTimes 4 roofRegion := by
      funext x y
      simp only [roofArm, rotateTimes, rotateRegion]
      congr 1 <;> omega
    rw [he]
    exact stable_rotate_times 4 _ stable_roof_region

/-- 不同臂上的点若相距至多四，二者都在公共端点的半径四球内。 -/
theorem roof_arms_close (i j : Nat) (p q : Point)
    (hi : i < 3) (hj : j < 3) (hij : i < j)
    (hp : roofArm i p.1 p.2) (hq : roofArm j q.1 q.2)
    (hw : within p q 4) : within (0,0) p 4 ∧ within (0,0) q 4 := by
  have hic : i=0 ∨ i=1 := by omega
  have hjc : j=1 ∨ j=2 := by omega
  rcases hic with rfl | rfl <;> rcases hjc with rfl | rfl
  · have heP := roof_envelope (p.1) (p.2) hp
    have heQ := roof_envelope (-q.1-q.2) (q.1) hq
    simp only [within] at hw ⊢
    omega
  · have heP := roof_envelope (p.1) (p.2) hp
    have heQ := roof_envelope (q.2) (-q.1-q.2) hq
    simp only [within] at hw ⊢
    omega
  · omega
  · have heP := roof_envelope (-p.1-p.2) (p.1) hp
    have heQ := roof_envelope (q.2) (-q.1-q.2) hq
    simp only [within] at hw ⊢
    omega

theorem roof_two_visible_near_origin (i j : Nat) (c : Point)
    (hi : i < 3) (hj : j < 3) (hij : i < j)
    (hp : inBallOf (fun p => roofArm i p.1 p.2) c 2)
    (hq : inBallOf (fun p => roofArm j p.1 p.2) c 2) : dT (0,0) c ≤ 6 := by
  obtain ⟨p,hp,hcp⟩ := hp
  obtain ⟨q,hq,hcq⟩ := hq
  have hd := ball_diameter_bound c p q 2
    ((within_iff_dT c p 2).mp hcp) ((within_iff_dT c q 2).mp hcq)
  have hn := (roof_arms_close i j p q hi hj hij hp hq
    ((within_iff_dT p q 4).mpr hd)).1
  apply (within_iff_dT (0,0) c 6).mp
  simp only [within] at hn hcp ⊢
  omega

theorem roof_tripod_near_origin (q : Point) (h : dT (0,0) q ≤ 8) :
    roofTripod q.1 q.2 ↔ finiteJunction 15 15 15 q.1 q.2 := by
  have hw := (within_iff_dT (0,0) q 8).mpr h
  have hw1 : within (0,0) (-q.1-q.2,q.1) 8 := by
    simp only [within] at hw ⊢; omega
  have hw2 : within (0,0) (q.2,-q.1-q.2) 8 := by
    simp only [within] at hw ⊢; omega
  have h0 := roof_near_origin q.1 q.2 hw
  have h1 := roof_near_origin (-q.1-q.2) q.1 hw1
  have h2 := roof_near_origin q.2 (-q.1-q.2) hw2
  simp only [roofTripod, roofArm]
  rw [h0,h1,h2]
  simp only [finiteJunction, finiteRay0, finiteRay2, finiteRay4, ray0, ray2, ray4]
  omega

/-- 对整个三绕路部件的任意中心，明确构造稳定的局部区域。 -/
theorem roof_tripod_local_regions (c : Point) :
    ∃ T : Region, StableRegion T ∧ ∀ q : Point, dT c q ≤ 2 →
      (roofTripod q.1 q.2 ↔ T q.1 q.2) := by
  by_cases hn : dT (0,0) c ≤ 6
  · refine ⟨finiteJunction 15 15 15,
      stable_finite_junction 15 15 15 (by decide) (by decide) (by decide), ?_⟩
    intro q hq
    apply roof_tripod_near_origin
    have := dT_triangle (0,0) c q
    omega
  · by_cases h0 : inBallOf (fun p => roofArm 0 p.1 p.2) c 2
    · have h1 : ¬ inBallOf (fun p => roofArm 1 p.1 p.2) c 2 := by
        intro hh
        exact hn (roof_two_visible_near_origin 0 1 c (by decide) (by decide) (by decide) h0 hh)
      have h2 : ¬ inBallOf (fun p => roofArm 2 p.1 p.2) c 2 := by
        intro hh
        exact hn (roof_two_visible_near_origin 0 2 c (by decide) (by decide) (by decide) h0 hh)
      refine ⟨roofArm 0, stable_roof_arm 0 (by decide), ?_⟩
      intro q hd
      constructor
      · intro hq
        rcases hq with hq | hq | hq
        · exact hq
        · exact False.elim (h1 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
        · exact False.elim (h2 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
      · exact Or.inl
    · by_cases h1 : inBallOf (fun p => roofArm 1 p.1 p.2) c 2
      · have h2 : ¬ inBallOf (fun p => roofArm 2 p.1 p.2) c 2 := by
          intro hh
          exact hn (roof_two_visible_near_origin 1 2 c (by decide) (by decide) (by decide) h1 hh)
        refine ⟨roofArm 1, stable_roof_arm 1 (by decide), ?_⟩
        intro q hd
        constructor
        · intro hq
          rcases hq with hq | hq | hq
          · exact False.elim (h0 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
          · exact hq
          · exact False.elim (h2 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
        · intro hq; exact Or.inr (Or.inl hq)
      · refine ⟨roofArm 2, stable_roof_arm 2 (by decide), ?_⟩
        intro q hd
        constructor
        · intro hq
          rcases hq with hq | hq | hq
          · exact False.elim (h0 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
          · exact False.elim (h1 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
          · exact hq
        · intro hq; exact Or.inr (Or.inr hq)

theorem stable_roof_tripod : StableRegion roofTripod :=
  stable_of_local_regions roofTripod roof_tripod_local_regions

theorem roof_tripod_residual_eq (p : Point) :
    Uset (fun q => close roofTripod q.1 q.2) p ↔ roofTripod p.1 p.2 :=
  residual_eq_of_stable roofTripod stable_roof_tripod p

/-- 三种无向三角格单位边，取规范方向。 -/
def hostStep : Nat → Point
  | 0 => (1,0)
  | 1 => (0,1)
  | _ => (1,-1)

def hostEnd (a : Point) (i : Nat) : Point :=
  (a.1+(hostStep i).1, a.2+(hostStep i).2)

def hostPoint (a : Point) (i : Nat) (t : Int) : Point :=
  (40*a.1+t*(hostStep i).1, 40*a.2+t*(hostStep i).2)

def onScaledHost (a : Point) (i : Nat) (p : Point) : Prop :=
  ∃ t : Int, 0 ≤ t ∧ t ≤ 40 ∧ p = hostPoint a i t

def hostsDisjoint (a b : Point) (i j : Nat) : Prop :=
  a ≠ b ∧ a ≠ hostEnd b j ∧ hostEnd a i ≠ b ∧ hostEnd a i ≠ hostEnd b j

theorem dT_symmetric (p q : Point) : dT p q = dT q p := by
  have hs : ∀ p q : Point, dT p q ≤ dT q p := by
    intro p q
    have h := (within_iff_dT q p (dT q p)).mpr (Nat.le_refl _)
    apply (within_iff_dT p q _).mp
    simp only [within] at h ⊢
    omega
  exact Nat.le_antisymm (hs p q) (hs q p)

/-- 任意整数位置的非关联宿主边放大 40 后，格点距离至少 20。 -/
theorem disjoint_hosts_separated (a b p q : Point) (i j : Nat)
    (hi : i < 3) (hj : j < 3) (hdis : hostsDisjoint a b i j)
    (hp : onScaledHost a i p) (hq : onScaledHost b j q) : 20 ≤ dT p q := by
  by_cases hd : dT p q ≤ 19
  · have hw := (within_iff_dT p q 19).mpr hd
    obtain ⟨t,ht0,ht40,rfl⟩ := hp
    obtain ⟨s,hs0,hs40,rfl⟩ := hq
    obtain ⟨ax,ay⟩ := a
    obtain ⟨bx,byy⟩ := b
    have hic : i=0 ∨ i=1 ∨ i=2 := by omega
    have hjc : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hic with rfl | rfl | rfl <;>
      rcases hjc with rfl | rfl | rfl <;>
      simp [hostsDisjoint, hostEnd, hostPoint, hostStep, within, Prod.mk.injEq] at hdis hw <;>
      omega
  · omega

def inHostTube (a : Point) (i : Nat) (p : Point) : Prop :=
  ∃ u : Point, onScaledHost a i u ∧ dT p u ≤ 5

theorem disjoint_host_tubes_separated (a b p q : Point) (i j : Nat)
    (hi : i < 3) (hj : j < 3) (hdis : hostsDisjoint a b i j)
    (hp : inHostTube a i p) (hq : inHostTube b j q) : 10 ≤ dT p q := by
  obtain ⟨u,hu,hpu⟩ := hp
  obtain ⟨v,hv,hqv⟩ := hq
  have hsep := disjoint_hosts_separated a b u v i j hi hj hdis hu hv
  have h1 := dT_triangle u p v
  have h2 := dT_triangle p q v
  have he := dT_symmetric u p
  omega

theorem disjoint_host_tubes_not_both_visible (a b c : Point) (i j : Nat)
    (hi : i < 3) (hj : j < 3) (hdis : hostsDisjoint a b i j) :
    ¬ (inBallOf (inHostTube a i) c 2 ∧ inBallOf (inHostTube b j) c 2) := by
  apply separated_regions_not_both_visible
  intro p q hp hq
  have := disjoint_host_tubes_separated a b p q i j hi hj hdis hp hq
  omega

theorem roof_projection (x y : Int) (h : roofRegion x y) :
    0 ≤ x+y ∧ x+y ≤ 40 ∧ dT (x,y) (x+y,0) ≤ 5 := by
  have he := roof_envelope x y h
  have hb : 0 ≤ x+y ∧ x+y ≤ 40 := by
    simp only [roofRegion, roofSegment] at h
    omega
  refine ⟨hb.1,hb.2,?_⟩
  apply (within_iff_dT _ _ 5).mp
  simp only [within]
  omega

def orientPoint : Nat → Point → Point
  | 0, p => p
  | 1, p => (-p.2,p.1+p.2)
  | _, p => (p.1+p.2,-p.1)

def scaledAnchor (a : Point) : Point := (40*a.1,40*a.2)

def orientedRoof (a : Point) (i : Nat) (p : Point) : Prop :=
  ∃ z : Point, roofRegion z.1 z.2 ∧ p = shiftPoint (scaledAnchor a) (orientPoint i z)

theorem within_orient (p q : Point) (i r : Nat) (hi : i < 3) :
    within (orientPoint i p) (orientPoint i q) r ↔ within p q r := by
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp only [orientPoint, within] <;> omega

theorem oriented_roof_in_host_tube (a p : Point) (i : Nat) (hi : i < 3)
    (hp : orientedRoof a i p) : inHostTube a i p := by
  obtain ⟨z,hz,rfl⟩ := hp
  have hzproj := roof_projection z.1 z.2 hz
  have he : shiftPoint (scaledAnchor a) (orientPoint i (z.1+z.2,0)) =
      hostPoint a i (z.1+z.2) := by
    have hc : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hc with rfl | rfl | rfl <;>
      simp [shiftPoint, scaledAnchor, orientPoint, hostPoint, hostStep]
  refine ⟨hostPoint a i (z.1+z.2), ⟨z.1+z.2,hzproj.1,hzproj.2.1,rfl⟩, ?_⟩
  have hw := (within_orient z (z.1+z.2,0) i 5 hi).mpr
    ((within_iff_dT z (z.1+z.2,0) 5).mpr hzproj.2.2)
  have hw' := (within_shift (scaledAnchor a) _ _ 5).mpr hw
  rw [he] at hw'
  exact (within_iff_dT _ _ 5).mp hw'

theorem disjoint_oriented_roofs_separated (a b p q : Point) (i j : Nat)
    (hi : i < 3) (hj : j < 3) (hdis : hostsDisjoint a b i j)
    (hp : orientedRoof a i p) (hq : orientedRoof b j q) : 10 ≤ dT p q :=
  disjoint_host_tubes_separated a b p q i j hi hj hdis
    (oriented_roof_in_host_tube a p i hi hp) (oriented_roof_in_host_tube b q j hj hq)

theorem disjoint_oriented_roofs_not_both_visible (a b c : Point) (i j : Nat)
    (hi : i < 3) (hj : j < 3) (hdis : hostsDisjoint a b i j) :
    ¬ (inBallOf (orientedRoof a i) c 2 ∧ inBallOf (orientedRoof b j) c 2) := by
  apply separated_regions_not_both_visible
  intro p q hp hq
  have := disjoint_oriented_roofs_separated a b p q i j hi hj hdis hp hq
  omega


/-- 负臂长表示缺失的臂，统一处理空集、单段、折线与三叉。 -/
theorem stable_finite_junction_any (a b c : Int) : StableRegion (finiteJunction a b c) := by
  intro x y
  constructor
  · intro hs
    have hsub : ∀ u v, finiteJunction a b c u v → (ray0 u v ∨ ray2 u v) ∨ ray4 u v := by
      intro u v h
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl h.1)
      · exact Or.inl (Or.inr h.1)
      · exact Or.inr h.1
    have hshape := (stable_junction x y).mp (allSix_close_mono _ _ hsub x y hs)
    by_cases hz : x=0 ∧ y=0
    · have hout := hs.1
      simp only [close, finiteJunction, finiteRay0, finiteRay2, finiteRay4, ray0, ray2, ray4] at hout ⊢
      omega
    · rcases hshape with (hshape | hshape) | hshape
      · have hout := hs.1
        simp only [close, finiteJunction, finiteRay0, finiteRay2, finiteRay4, ray0, ray2, ray4] at hout
        apply Or.inl; apply Or.inl
        simp only [finiteRay0, ray0] at hshape ⊢
        omega
      · have hout := hs.2.2.1
        simp only [close, finiteJunction, finiteRay0, finiteRay2, finiteRay4, ray0, ray2, ray4] at hout
        apply Or.inl; apply Or.inr
        simp only [finiteRay2, ray2] at hshape ⊢
        omega
      · have hout := hs.2.2.2.2.1
        simp only [close, finiteJunction, finiteRay0, finiteRay2, finiteRay4, ray0, ray2, ray4] at hout
        apply Or.inr
        simp only [finiteRay4, ray4] at hshape ⊢
        omega
  · exact mem_implies_six_close _ (x,y)

inductive RouteKind where
  | absent | straight | forward | reverse
  deriving DecidableEq

def routeVariant : RouteKind → Region
  | .absent => fun _ _ => False
  | .straight => finiteRay0 40
  | .forward => roofRegion
  | .reverse => fun x y => roofRegion (40-x) (-y)

def routeLength : RouteKind → Int
  | .absent => -1
  | _ => 15

theorem stable_variant (k : RouteKind) : StableRegion (routeVariant k) := by
  cases k with
  | absent => exact stable_empty
  | straight => exact stable_finite_segment 40
  | forward => exact stable_roof_region
  | reverse =>
    have he : routeVariant .reverse = translateRegion (rotateTimes 3 roofRegion) 40 0 := by
      funext x y
      simp only [routeVariant, translateRegion, rotateTimes, rotateRegion]
      congr 1 <;> omega
    rw [he]
    exact stable_translate _ (stable_rotate_times 3 _ stable_roof_region) 40 0

/-- 正反观察统一的带状界：偏离轴线的点必须在中间区段。 -/
theorem variant_envelope (k : RouteKind) (x y : Int) (h : routeVariant k x y) :
    0 ≤ x+y ∧ x+y ≤ 40 ∧ -5 ≤ y ∧ y ≤ 5 ∧ (y=0 ∨ 15 ≤ x+y) := by
  cases k <;>
    simp only [routeVariant, finiteRay0, ray0, roofRegion, roofSegment] at h <;> omega

theorem variant_near_origin (k : RouteKind) (x y : Int) (h : within (0,0) (x,y) 8) :
    routeVariant k x y ↔ finiteRay0 (routeLength k) x y := by
  simp only [within] at h
  cases k <;>
    simp only [routeVariant, routeLength, finiteRay0, ray0, roofRegion, roofSegment] <;> constructor <;> intro hq <;> (first | exact False.elim hq | omega)

def mixedArm (ks : Nat → RouteKind) (i : Nat) : Region :=
  match i with
  | 0 => routeVariant (ks 0)
  | 1 => fun x y => routeVariant (ks 1) (-x-y) x
  | 2 => fun x y => routeVariant (ks 2) y (-x-y)
  | _ => fun _ _ => False

def mixedTripod (ks : Nat → RouteKind) : Region := fun x y =>
  mixedArm ks 0 x y ∨ mixedArm ks 1 x y ∨ mixedArm ks 2 x y

theorem stable_mixed_arm (ks : Nat → RouteKind) (i : Nat) (hi : i < 3) :
    StableRegion (mixedArm ks i) := by
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact stable_variant (ks 0)
  · have he : mixedArm ks 1 = rotateTimes 2 (routeVariant (ks 1)) := by
      funext x y
      simp only [mixedArm, rotateTimes, rotateRegion]
      congr 1 <;> omega
    rw [he]
    exact stable_rotate_times 2 _ (stable_variant (ks 1))
  · have he : mixedArm ks 2 = rotateTimes 4 (routeVariant (ks 2)) := by
      funext x y
      simp only [mixedArm, rotateTimes, rotateRegion]
      congr 1 <;> omega
    rw [he]
    exact stable_rotate_times 4 _ (stable_variant (ks 2))

theorem mixed_arms_close (ks : Nat → RouteKind) (i j : Nat) (p q : Point)
    (hi : i < 3) (hj : j < 3) (hij : i < j)
    (hp : mixedArm ks i p.1 p.2) (hq : mixedArm ks j q.1 q.2)
    (hw : within p q 4) : within (0,0) p 4 ∧ within (0,0) q 4 := by
  have hic : i=0 ∨ i=1 := by omega
  have hjc : j=1 ∨ j=2 := by omega
  rcases hic with rfl | rfl <;> rcases hjc with rfl | rfl
  · have heP := variant_envelope (ks 0) (p.1) (p.2) hp
    have heQ := variant_envelope (ks 1) (-q.1-q.2) (q.1) hq
    simp only [within] at hw ⊢
    omega
  · have heP := variant_envelope (ks 0) (p.1) (p.2) hp
    have heQ := variant_envelope (ks 2) (q.2) (-q.1-q.2) hq
    simp only [within] at hw ⊢
    omega
  · omega
  · have heP := variant_envelope (ks 1) (-p.1-p.2) (p.1) hp
    have heQ := variant_envelope (ks 2) (q.2) (-q.1-q.2) hq
    simp only [within] at hw ⊢
    omega
theorem mixed_two_visible_near_origin (ks : Nat → RouteKind) (i j : Nat) (c : Point)
    (hi : i < 3) (hj : j < 3) (hij : i < j)
    (hp : inBallOf (fun p => mixedArm ks i p.1 p.2) c 2)
    (hq : inBallOf (fun p => mixedArm ks j p.1 p.2) c 2) : dT (0,0) c ≤ 6 := by
  obtain ⟨p,hp,hcp⟩ := hp
  obtain ⟨q,hq,hcq⟩ := hq
  have hd := ball_diameter_bound c p q 2
    ((within_iff_dT c p 2).mp hcp) ((within_iff_dT c q 2).mp hcq)
  have hn := (mixed_arms_close ks i j p q hi hj hij hp hq
    ((within_iff_dT p q 4).mpr hd)).1
  apply (within_iff_dT (0,0) c 6).mp
  simp only [within] at hn hcp ⊢
  omega


theorem mixed_tripod_near_origin (ks : Nat → RouteKind) (q : Point) (h : dT (0,0) q ≤ 8) :
    mixedTripod ks q.1 q.2 ↔
      finiteJunction (routeLength (ks 0)) (routeLength (ks 2)) (routeLength (ks 1)) q.1 q.2 := by
  have hw := (within_iff_dT (0,0) q 8).mpr h
  have hw1 : within (0,0) (-q.1-q.2,q.1) 8 := by
    simp only [within] at hw ⊢; omega
  have hw2 : within (0,0) (q.2,-q.1-q.2) 8 := by
    simp only [within] at hw ⊢; omega
  have h0 := variant_near_origin (ks 0) q.1 q.2 hw
  have h1 := variant_near_origin (ks 1) (-q.1-q.2) q.1 hw1
  have h2 := variant_near_origin (ks 2) q.2 (-q.1-q.2) hw2
  simp only [mixedTripod, mixedArm]
  rw [h0,h1,h2]
  simp only [finiteJunction, finiteRay0, finiteRay2, finiteRay4, ray0, ray2, ray4]
  omega

theorem mixed_tripod_local_regions (ks : Nat → RouteKind) (c : Point) :
    ∃ T : Region, StableRegion T ∧ ∀ q : Point, dT c q ≤ 2 →
      ((mixedTripod ks) q.1 q.2 ↔ T q.1 q.2) := by
  by_cases hn : dT (0,0) c ≤ 6
  · refine ⟨finiteJunction (routeLength (ks 0)) (routeLength (ks 2)) (routeLength (ks 1)),
      stable_finite_junction_any _ _ _, ?_⟩
    intro q hq
    apply mixed_tripod_near_origin ks
    have := dT_triangle (0,0) c q
    omega
  · by_cases h0 : inBallOf (fun p => mixedArm ks 0 p.1 p.2) c 2
    · have h1 : ¬ inBallOf (fun p => mixedArm ks 1 p.1 p.2) c 2 := by
        intro hh
        exact hn (mixed_two_visible_near_origin ks 0 1 c (by decide) (by decide) (by decide) h0 hh)
      have h2 : ¬ inBallOf (fun p => mixedArm ks 2 p.1 p.2) c 2 := by
        intro hh
        exact hn (mixed_two_visible_near_origin ks 0 2 c (by decide) (by decide) (by decide) h0 hh)
      refine ⟨mixedArm ks 0, stable_mixed_arm ks 0 (by decide), ?_⟩
      intro q hd
      constructor
      · intro hq
        rcases hq with hq | hq | hq
        · exact hq
        · exact False.elim (h1 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
        · exact False.elim (h2 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
      · exact Or.inl
    · by_cases h1 : inBallOf (fun p => mixedArm ks 1 p.1 p.2) c 2
      · have h2 : ¬ inBallOf (fun p => mixedArm ks 2 p.1 p.2) c 2 := by
          intro hh
          exact hn (mixed_two_visible_near_origin ks 1 2 c (by decide) (by decide) (by decide) h1 hh)
        refine ⟨mixedArm ks 1, stable_mixed_arm ks 1 (by decide), ?_⟩
        intro q hd
        constructor
        · intro hq
          rcases hq with hq | hq | hq
          · exact False.elim (h0 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
          · exact hq
          · exact False.elim (h2 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
        · intro hq; exact Or.inr (Or.inl hq)
      · refine ⟨mixedArm ks 2, stable_mixed_arm ks 2 (by decide), ?_⟩
        intro q hd
        constructor
        · intro hq
          rcases hq with hq | hq | hq
          · exact False.elim (h0 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
          · exact False.elim (h1 ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
          · exact hq
        · intro hq; exact Or.inr (Or.inr hq)


theorem stable_mixed_tripod (ks : Nat → RouteKind) : StableRegion (mixedTripod ks) :=
  stable_of_local_regions (mixedTripod ks) (mixed_tripod_local_regions ks)

theorem mixed_tripod_residual_eq (ks : Nat → RouteKind) (p : Point) :
    Uset (fun q => close (mixedTripod ks) q.1 q.2) p ↔ mixedTripod ks p.1 p.2 :=
  residual_eq_of_stable (mixedTripod ks) (stable_mixed_tripod ks) p

/-- 有限蜂窝宿主图的一条规范边，方向与两端蜂窝条件都是结构字段。 -/
structure HoneyHost where
  start : Point
  direction : Fin 3
  start_mem : honeycombW start
  end_mem : honeycombW (hostEnd start direction.val)

def HoneyHost.finish (e : HoneyHost) : Point := hostEnd e.start e.direction.val
def hostIncident (e : HoneyHost) (v : Point) : Prop := v=e.start ∨ v=e.finish
def redEnd (e : HoneyHost) : Point := if color e.start = 1 then e.start else e.finish
def blueEnd (e : HoneyHost) : Point := if color e.start = 1 then e.finish else e.start

theorem honey_host_colors (e : HoneyHost) :
    (color e.start = 1 ∧ color e.finish = 2) ∨
    (color e.start = 2 ∧ color e.finish = 1) := by
  have hs := e.start_mem
  have ht := e.end_mem
  have hd := e.direction.isLt
  have hc : e.direction.val=0 ∨ e.direction.val=1 ∨ e.direction.val=2 := by omega
  rcases hc with hc | hc | hc <;>
    simp only [HoneyHost.finish, hostEnd, hc, hostStep, honeycombW, color] at hs ht ⊢ <;> omega

theorem red_end_color (e : HoneyHost) : color (redEnd e) = 1 := by
  have h := honey_host_colors e
  unfold redEnd
  split <;> omega

theorem blue_end_color (e : HoneyHost) : color (blueEnd e) = 2 := by
  have h := honey_host_colors e
  unfold blueEnd
  split <;> omega

theorem incident_iff_colored_ends (e : HoneyHost) (v : Point) :
    hostIncident e v ↔ v=redEnd e ∨ v=blueEnd e := by
  by_cases h : color e.start=1 <;> simp [hostIncident,redEnd,blueEnd,h,or_comm]

theorem shared_vertex_colored (e f : HoneyHost) (v : Point)
    (he : hostIncident e v) (hf : hostIncident f v) :
    redEnd e = redEnd f ∨ blueEnd e = blueEnd f := by
  have he' := (incident_iff_colored_ends e v).mp he
  have hf' := (incident_iff_colored_ends f v).mp hf
  rcases he' with he' | he' <;> rcases hf' with hf' | hf'
  · exact Or.inl (he'.symm.trans hf')
  · have hc := congrArg color (he'.symm.trans hf')
    rw [red_end_color,blue_end_color] at hc
    omega
  · have hc := congrArg color (he'.symm.trans hf')
    rw [blue_end_color,red_end_color] at hc
    omega
  · exact Or.inr (he'.symm.trans hf')

def hostVisible (e : HoneyHost) (c : Point) : Prop :=
  inBallOf (inHostTube e.start e.direction.val) c 2

theorem visible_hosts_share_colored (e f : HoneyHost) (c : Point)
    (he : hostVisible e c) (hf : hostVisible f c) :
    redEnd e = redEnd f ∨ blueEnd e = blueEnd f := by
  by_cases h : redEnd e = redEnd f ∨ blueEnd e = blueEnd f
  · exact h
  · have hd : hostsDisjoint e.start f.start e.direction.val f.direction.val := by
      refine ⟨?_,?_,?_,?_⟩
      · intro hh
        exact h (shared_vertex_colored e f e.start (Or.inl rfl) (Or.inl hh))
      · intro hh
        exact h (shared_vertex_colored e f e.start (Or.inl rfl) (Or.inr hh))
      · intro hh
        exact h (shared_vertex_colored e f e.finish (Or.inr rfl) (Or.inl hh))
      · intro hh
        exact h (shared_vertex_colored e f e.finish (Or.inr rfl) (Or.inr hh))
    exact False.elim (disjoint_host_tubes_not_both_visible e.start f.start c
      e.direction.val f.direction.val e.direction.isLt f.direction.isLt hd ⟨he,hf⟩)

/-- 二分图中两两相交的非空边族必有共同端点；不假设该结论。 -/
theorem pairwise_coordinates_common {α β γ : Type} (L : α → β) (R : α → γ)
    (P : α → Prop) (e0 : α) (h0 : P e0)
    (hpair : ∀ e f, P e → P f → L e=L f ∨ R e=R f) :
    (∀ e, P e → L e=L e0) ∨ (∀ e, P e → R e=R e0) := by
  classical
  by_cases hex : ∃ e, P e ∧ L e ≠ L e0
  · obtain ⟨e1,h1,hne⟩ := hex
    have hr : R e1=R e0 := by
      rcases hpair e1 e0 h1 h0 with hl | hr
      · exact False.elim (hne hl)
      · exact hr
    apply Or.inr
    intro e he
    rcases hpair e e0 he h0 with hl | hr0
    · rcases hpair e e1 he h1 with hl1 | hr1
      · exact False.elim (hne (hl1.symm.trans hl))
      · exact hr1.trans hr
    · exact hr0
  · apply Or.inl
    intro e he
    by_cases hh : L e=L e0
    · exact hh
    · exact False.elim (hex ⟨e,he,hh⟩)

/-- 任意有限蜂窝边表中，同一半径二球可见的边都有同一个公共端点。 -/
theorem visible_hosts_common_endpoint (E : List HoneyHost) (c : Point)
    (hne : ∃ e, e ∈ E ∧ hostVisible e c) :
    ∃ v : Point, honeycombW v ∧ ∀ e, e ∈ E → hostVisible e c → hostIncident e v := by
  obtain ⟨e0,he0,hv0⟩ := hne
  have hcommon := pairwise_coordinates_common redEnd blueEnd
    (fun e => e ∈ E ∧ hostVisible e c) e0 ⟨he0,hv0⟩
    (fun e f he hf => visible_hosts_share_colored e f c he.2 hf.2)
  rcases hcommon with hred | hblue
  · refine ⟨redEnd e0, ?_, ?_⟩
    · unfold honeycombW
      rw [red_end_color]
      decide
    · intro e he hv
      apply (incident_iff_colored_ends e _).mpr
      exact Or.inl (hred e ⟨he,hv⟩).symm
  · refine ⟨blueEnd e0, ?_, ?_⟩
    · unfold honeycombW
      rw [blue_end_color]
      decide
    · intro e he hv
      apply (incident_iff_colored_ends e _).mpr
      exact Or.inr (hblue e ⟨he,hv⟩).symm

structure RoutedHost where
  host : HoneyHost
  detour : Bool

def hostRoute (e : RoutedHost) (p : Point) : Prop :=
  if e.detour then orientedRoof e.host.start e.host.direction.val p
  else onScaledHost e.host.start e.host.direction.val p

def routeVisible (e : RoutedHost) (c : Point) : Prop := inBallOf (hostRoute e) c 2

def routedRegion (E : List RoutedHost) : Region := fun x y =>
  ∃ e, e ∈ E ∧ hostRoute e (x,y)

theorem route_in_host_tube (e : RoutedHost) (p : Point) (hp : hostRoute e p) :
    inHostTube e.host.start e.host.direction.val p := by
  unfold hostRoute at hp
  split at hp
  · exact oriented_roof_in_host_tube _ _ _ e.host.direction.isLt hp
  · exact ⟨p,hp,by simp [dT]⟩

theorem route_visible_implies_host_visible (e : RoutedHost) (c : Point)
    (h : routeVisible e c) : hostVisible e.host c := by
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,route_in_host_tube e p hp,hd⟩

theorem visible_routes_common_endpoint (E : List RoutedHost) (c : Point)
    (hne : ∃ e, e ∈ E ∧ routeVisible e c) :
    ∃ v : Point, honeycombW v ∧ ∀ e, e ∈ E → routeVisible e c → hostIncident e.host v := by
  obtain ⟨e0,he0,hv0⟩ := hne
  have hn : ∃ e, e ∈ E.map RoutedHost.host ∧ hostVisible e c :=
    ⟨e0.host,List.mem_map.mpr ⟨e0,he0,rfl⟩,route_visible_implies_host_visible e0 c hv0⟩
  obtain ⟨v,hv,hh⟩ := visible_hosts_common_endpoint (E.map RoutedHost.host) c hn
  refine ⟨v,hv,?_⟩
  intro e he hve
  exact hh e.host (List.mem_map.mpr ⟨e,he,rfl⟩) (route_visible_implies_host_visible e c hve)

/-- 空可见族或围绕单个端点的可见族；与任意有限路径并集直接相连。 -/
theorem routed_region_local_star (E : List RoutedHost) (c : Point) :
    (∀ q : Point, dT c q ≤ 2 → ¬ routedRegion E q.1 q.2) ∨
    (∃ v : Point, honeycombW v ∧ ∀ e, e ∈ E → routeVisible e c → hostIncident e.host v) := by
  classical
  by_cases h : ∃ e, e ∈ E ∧ routeVisible e c
  · exact Or.inr (visible_routes_common_endpoint E c h)
  · apply Or.inl
    intro q hd hq
    obtain ⟨e,he,hroute⟩ := hq
    exact h ⟨e,he,⟨q,hroute,(within_iff_dT c q 2).mpr hd⟩⟩

def routedStarRegion (E : List RoutedHost) (v : Point) : Region := fun x y =>
  ∃ e, e ∈ E ∧ hostIncident e.host v ∧ hostRoute e (x,y)

/-- 任意局部交集为空，或精确等于某个宿主端点的关联路径子图的局部交集。 -/
theorem routed_region_local_star_eq (E : List RoutedHost) (c : Point) :
    (∀ q : Point, dT c q ≤ 2 → ¬ routedRegion E q.1 q.2) ∨
    (∃ v : Point, honeycombW v ∧ ∀ q : Point, dT c q ≤ 2 →
      (routedRegion E q.1 q.2 ↔ routedStarRegion E v q.1 q.2)) := by
  rcases routed_region_local_star E c with he | ⟨v,hv,hs⟩
  · exact Or.inl he
  · apply Or.inr
    refine ⟨v,hv,?_⟩
    intro q hd
    constructor
    · rintro ⟨e,he,hroute⟩
      have hvisible : routeVisible e c := ⟨q,hroute,(within_iff_dT c q 2).mpr hd⟩
      exact ⟨e,he,hs e he hvisible,hroute⟩
    · rintro ⟨e,he,_,hroute⟩
      exact ⟨e,he,hroute⟩

def hostPlaced (a : Point) (i : Nat) (z : Point) : Point :=
  shiftPoint (scaledAnchor a) (orientPoint i z)

def hostLocal (a : Point) (i : Nat) (p : Point) : Point :=
  let x := p.1-40*a.1
  let y := p.2-40*a.2
  match i with
  | 0 => (x,y)
  | 1 => (x+y,-x)
  | _ => (-y,x+y)

theorem host_local_placed (a z : Point) (i : Nat) (hi : i < 3) :
    hostLocal a i (hostPlaced a i z) = z := by
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl | rfl | rfl <;> apply Prod.ext <;>
    simp only [hostLocal,hostPlaced,shiftPoint,scaledAnchor,orientPoint] <;> omega

theorem host_placed_local (a p : Point) (i : Nat) (hi : i < 3) :
    hostPlaced a i (hostLocal a i p) = p := by
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl | rfl | rfl <;> apply Prod.ext <;>
    simp only [hostLocal,hostPlaced,shiftPoint,scaledAnchor,orientPoint] <;> omega

theorem host_placed_baseline (a : Point) (i : Nat) (t : Int) (hi : i < 3) :
    hostPlaced a i (t,0) = hostPoint a i t := by
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl | rfl | rfl <;>
    simp [hostPlaced,shiftPoint,scaledAnchor,orientPoint,hostPoint,hostStep]

theorem oriented_roof_iff_local (a p : Point) (i : Nat) (hi : i < 3) :
    orientedRoof a i p ↔ roofRegion (hostLocal a i p).1 (hostLocal a i p).2 := by
  constructor
  · rintro ⟨z,hz,hp⟩
    change p = hostPlaced a i z at hp
    rw [hp,host_local_placed a z i hi]
    exact hz
  · intro hp
    exact ⟨hostLocal a i p,hp,(host_placed_local a p i hi).symm⟩

theorem on_scaled_host_iff_local (a p : Point) (i : Nat) (hi : i < 3) :
    onScaledHost a i p ↔ finiteRay0 40 (hostLocal a i p).1 (hostLocal a i p).2 := by
  constructor
  · rintro ⟨t,ht0,ht40,hp⟩
    have hl : hostLocal a i p = (t,0) := by
      rw [hp,← host_placed_baseline a i t hi]
      exact host_local_placed a (t,0) i hi
    rw [hl]
    exact ⟨⟨ht0,rfl⟩,ht40⟩
  · intro hp
    refine ⟨(hostLocal a i p).1,hp.1.1,hp.2,?_⟩
    have hl : hostLocal a i p = ((hostLocal a i p).1,0) := Prod.ext rfl hp.1.2
    rw [← host_placed_baseline a i _ hi,← hl]
    exact (host_placed_local a p i hi).symm

theorem host_route_iff_local (e : RoutedHost) (p : Point) :
    hostRoute e p ↔ routeVariant (if e.detour then .forward else .straight)
      (hostLocal e.host.start e.host.direction.val p).1
      (hostLocal e.host.start e.host.direction.val p).2 := by
  unfold hostRoute
  split
  · exact oriented_roof_iff_local _ _ _ e.host.direction.isLt
  · exact on_scaled_host_iff_local _ _ _ e.host.direction.isLt

theorem host_direction_colors (e : HoneyHost) :
    (e.direction.val=0 → color e.start=1 ∧ color e.finish=2) ∧
    (e.direction.val=1 ∨ e.direction.val=2 → color e.start=2 ∧ color e.finish=1) := by
  have hs := e.start_mem
  have ht := e.end_mem
  constructor
  · intro hd
    simp only [HoneyHost.finish,hostEnd,hd,hostStep,honeycombW,color] at hs ht ⊢
    omega
  · intro hd
    rcases hd with hd | hd <;>
      simp only [HoneyHost.finish,hostEnd,hd,hostStep,honeycombW,color] at hs ht ⊢ <;> omega

theorem host_start_ne_finish (e : HoneyHost) : e.start ≠ e.finish := by
  intro he
  have hc := congrArg color he
  have hh := honey_host_colors e
  omega

/-- 颜色 1 的节点直接平移，颜色 2 的节点再逆旋转 60°。 -/
def nodeLocal (v p : Point) : Point :=
  let x := p.1-40*v.1
  let y := p.2-40*v.2
  if color v=1 then (x,y) else (x+y,-x)

def nodeSlot (v : Point) (i : Nat) : Nat :=
  if color v=1 then i else
    match i with
    | 0 => 2
    | 1 => 0
    | _ => 1

def endpointKind (e : RoutedHost) (v : Point) : RouteKind :=
  if e.detour then (if v=e.host.start then .forward else .reverse) else .straight

theorem node_slot_lt (v : Point) (i : Nat) (hi : i < 3) : nodeSlot v i < 3 := by
  unfold nodeSlot
  split
  · exact hi
  · have hc : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide

/-- 实际路径在任一端点归一化后，精确等于对应方向的正向/反向/直线臂。 -/
theorem host_route_endpoint_frame (e : RoutedHost) (v p : Point)
    (hv : hostIncident e.host v) :
    hostRoute e p ↔
      mixedArm (fun _ => endpointKind e v) (nodeSlot v e.host.direction.val)
        (nodeLocal v p).1 (nodeLocal v p).2 := by
  rw [host_route_iff_local]
  have hc := host_direction_colors e.host
  have hn := host_start_ne_finish e.host
  have hi := e.host.direction.isLt
  have hd : e.host.direction.val=0 ∨ e.host.direction.val=1 ∨ e.host.direction.val=2 := by omega
  rcases hd with hd | hd | hd
  · obtain ⟨hs,ht⟩ := hc.1 hd
    rcases hv with rfl | rfl <;> cases hdet : e.detour <;>
      simp [endpointKind,nodeSlot,nodeLocal,hs,ht,hd,hdet,hn,Ne.symm hn,
        mixedArm,routeVariant,hostLocal,
        finiteRay0,ray0] <;> (try simp only [HoneyHost.finish,hostEnd,hd,hostStep]) <;>
      first | (apply Iff.of_eq; congr 1 <;> omega) | omega
  · obtain ⟨hs,ht⟩ := hc.2 (Or.inl hd)
    rcases hv with rfl | rfl <;> cases hdet : e.detour <;>
      simp [endpointKind,nodeSlot,nodeLocal,hs,ht,hd,hdet,hn,Ne.symm hn,
        mixedArm,routeVariant,hostLocal,
        finiteRay0,ray0] <;> (try simp only [HoneyHost.finish,hostEnd,hd,hostStep]) <;>
      first | (apply Iff.of_eq; congr 1 <;> omega) | omega
  · obtain ⟨hs,ht⟩ := hc.2 (Or.inr hd)
    rcases hv with rfl | rfl <;> cases hdet : e.detour <;>
      simp [endpointKind,nodeSlot,nodeLocal,hs,ht,hd,hdet,hn,Ne.symm hn,
        mixedArm,routeVariant,hostLocal,
        finiteRay0,ray0] <;> (try simp only [HoneyHost.finish,hostEnd,hd,hostStep]) <;>
      first | (apply Iff.of_eq; congr 1 <;> omega) | omega

def nodeFrame (v : Point) (T : Region) : Region :=
  fun x y => T (nodeLocal v (x,y)).1 (nodeLocal v (x,y)).2

theorem stable_node_frame (v : Point) (T : Region) (hT : StableRegion T) :
    StableRegion (nodeFrame v T) := by
  by_cases hc : color v=1
  · have he : nodeFrame v T = translateRegion T (40*v.1) (40*v.2) := by
      funext x y
      simp [nodeFrame,nodeLocal,hc,translateRegion]
    rw [he]
    exact stable_translate T hT _ _
  · have he : nodeFrame v T = translateRegion (rotateTimes 5 T) (40*v.1) (40*v.2) := by
      funext x y
      simp only [nodeFrame,nodeLocal,hc,ite_false,translateRegion,rotateTimes,rotateRegion]
      congr 1 <;> omega
    rw [he]
    exact stable_translate _ (stable_rotate_times 5 T hT) _ _

theorem node_slot_injective (v : Point) (i j : Nat) (hi : i<3) (hj : j<3)
    (h : nodeSlot v i = nodeSlot v j) : i=j := by
  by_cases hc : color v=1
  · simpa [nodeSlot,hc] using h
  · have hi' : i=0 ∨ i=1 ∨ i=2 := by omega
    have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      simp [nodeSlot,hc] at h ⊢

theorem incident_same_direction_start (e f : HoneyHost) (v : Point)
    (he : hostIncident e v) (hf : hostIncident f v)
    (hd : e.direction.val=f.direction.val) : e.start=f.start := by
  have hcE := host_direction_colors e
  have hcF := host_direction_colors f
  have hl := e.direction.isLt
  have hcases : e.direction.val=0 ∨ e.direction.val=1 ∨ e.direction.val=2 := by omega
  have hcolor : color e.start=color f.start := by
    rcases hcases with hh | hh | hh
    · have hec := hcE.1 hh
      have hfc := hcF.1 (hd.symm.trans hh)
      omega
    · have hec := hcE.2 (Or.inl hh)
      have hfc := hcF.2 (Or.inl (hd.symm.trans hh))
      omega
    · have hec := hcE.2 (Or.inr hh)
      have hfc := hcF.2 (Or.inr (hd.symm.trans hh))
      omega
  have hE := honey_host_colors e
  have hF := honey_host_colors f
  rcases he with he | he <;> rcases hf with hf | hf
  · exact he.symm.trans hf
  · have hh := congrArg color (he.symm.trans hf)
    omega
  · have hh := congrArg color (he.symm.trans hf)
    omega
  · have hh := he.symm.trans hf
    apply Prod.ext
    · have hx := congrArg Prod.fst hh
      simp only [HoneyHost.finish,hostEnd,hd] at hx
      omega
    · have hy := congrArg Prod.snd hh
      simp only [HoneyHost.finish,hostEnd,hd] at hy
      omega

theorem same_node_slot_key (e f : HoneyHost) (v : Point)
    (he : hostIncident e v) (hf : hostIncident f v)
    (hs : nodeSlot v e.direction.val=nodeSlot v f.direction.val) :
    e.start=f.start ∧ e.direction.val=f.direction.val := by
  have hd := node_slot_injective v _ _ e.direction.isLt f.direction.isLt hs
  exact ⟨incident_same_direction_start e f v he hf hd,hd⟩

/-- 同一规范宿主边只能选一种布线；允许重复列出完全相同的选择。 -/
def UniqueRouting (E : List RoutedHost) : Prop :=
  ∀ e, e ∈ E → ∀ f, f ∈ E → e.host.start=f.host.start →
    e.host.direction.val=f.host.direction.val → e.detour=f.detour

def routeHostList (H : List HoneyHost) (choose : Point → Nat → Bool) : List RoutedHost :=
  H.map (fun h => ⟨h,choose h.start h.direction.val⟩)

theorem route_host_list_unique (H : List HoneyHost) (choose : Point → Nat → Bool) :
    UniqueRouting (routeHostList H choose) := by
  intro e he f hf hs hd
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hf
  change choose a.start a.direction.val = choose b.start b.direction.val
  change a.start=b.start at hs
  change a.direction.val=b.direction.val at hd
  rw [hs,hd]

theorem endpoint_kind_eq_same_slot (E : List RoutedHost) (hU : UniqueRouting E)
    (e f : RoutedHost) (v : Point) (he : e∈E) (hf : f∈E)
    (hve : hostIncident e.host v) (hvf : hostIncident f.host v)
    (hs : nodeSlot v e.host.direction.val=nodeSlot v f.host.direction.val) :
    endpointKind e v=endpointKind f v := by
  have hk := same_node_slot_key e.host f.host v hve hvf hs
  have hd := hU e he f hf hk.1 hk.2
  simp only [endpointKind,hd,hk.1]

noncomputable def nodeKinds (E : List RoutedHost) (v : Point) (i : Nat) : RouteKind := by
  classical
  exact if h : ∃ e, e∈E ∧ hostIncident e.host v ∧ nodeSlot v e.host.direction.val=i
    then endpointKind (Classical.choose h) v else .absent

theorem node_kinds_case (E : List RoutedHost) (v : Point) (i : Nat) :
    (∃ e, e∈E ∧ hostIncident e.host v ∧ nodeSlot v e.host.direction.val=i ∧
      nodeKinds E v i=endpointKind e v) ∨ nodeKinds E v i=.absent := by
  classical
  by_cases h : ∃ e, e∈E ∧ hostIncident e.host v ∧ nodeSlot v e.host.direction.val=i
  · have hs := Classical.choose_spec h
    exact Or.inl ⟨Classical.choose h,hs.1,hs.2.1,hs.2.2,by simp [nodeKinds,h]⟩
  · exact Or.inr (by simp [nodeKinds,h])

theorem node_kinds_agree (E : List RoutedHost) (hU : UniqueRouting E)
    (e : RoutedHost) (v : Point) (he : e∈E) (hv : hostIncident e.host v) :
    nodeKinds E v (nodeSlot v e.host.direction.val)=endpointKind e v := by
  classical
  have hex : ∃ f, f∈E ∧ hostIncident f.host v ∧
      nodeSlot v f.host.direction.val=nodeSlot v e.host.direction.val := ⟨e,he,hv,rfl⟩
  have hs := Classical.choose_spec hex
  simp only [nodeKinds,dif_pos hex]
  exact endpoint_kind_eq_same_slot E hU (Classical.choose hex) e v hs.1 he hs.2.1 hv hs.2.2

theorem mixed_arm_congr_kind (ks ls : Nat → RouteKind) (i : Nat) (x y : Int)
    (hi : i<3) (hk : ks i=ls i) : mixedArm ks i x y ↔ mixedArm ls i x y := by
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp only [mixedArm,hk]

theorem mixed_arm_nonabsent (ks : Nat → RouteKind) (i : Nat) (x y : Int)
    (hi : i<3) (hp : mixedArm ks i x y) : ks i ≠ .absent := by
  intro hk
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp [mixedArm,hk,routeVariant] at hp

theorem mixed_tripod_iff_arm (ks : Nat → RouteKind) (x y : Int) :
    mixedTripod ks x y ↔ ∃ i : Nat, i<3 ∧ mixedArm ks i x y := by
  constructor
  · intro h
    rcases h with h | h | h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  · rintro ⟨i,hi,hp⟩
    have hc : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hc with rfl | rfl | rfl
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)

/-- 实际关联路径并集精确等于按边表选择的三臂模板。 -/
theorem routed_star_eq_frame (E : List RoutedHost) (hU : UniqueRouting E) (v : Point) :
    routedStarRegion E v = nodeFrame v (mixedTripod (nodeKinds E v)) := by
  funext x y
  apply propext
  change routedStarRegion E v x y ↔
    mixedTripod (nodeKinds E v) (nodeLocal v (x,y)).1 (nodeLocal v (x,y)).2
  rw [mixed_tripod_iff_arm]
  constructor
  · rintro ⟨e,he,hv,hp⟩
    have hs := node_slot_lt v _ e.host.direction.isLt
    refine ⟨nodeSlot v e.host.direction.val,hs,?_⟩
    apply (mixed_arm_congr_kind (nodeKinds E v) (fun _ => endpointKind e v)
      _ _ _ hs (node_kinds_agree E hU e v he hv)).mpr
    exact (host_route_endpoint_frame e v (x,y) hv).mp hp
  · rintro ⟨i,hi,hp⟩
    rcases node_kinds_case E v i with ⟨e,he,hv,hs,hk⟩ | hk
    · refine ⟨e,he,hv,?_⟩
      apply (host_route_endpoint_frame e v (x,y) hv).mpr
      rw [hs]
      exact (mixed_arm_congr_kind (nodeKinds E v) (fun _ => endpointKind e v)
        i _ _ hi hk).mp hp
    · exact False.elim (mixed_arm_nonabsent (nodeKinds E v) i _ _ hi hp hk)

theorem stable_routed_star (E : List RoutedHost) (hU : UniqueRouting E) (v : Point) :
    StableRegion (routedStarRegion E v) := by
  rw [routed_star_eq_frame E hU v]
  exact stable_node_frame v _ (stable_mixed_tripod (nodeKinds E v))

/-- 任意有限蜂窝边路径并集的全局稳定性，唯一选路条件明确列出。 -/
theorem stable_routed_region (E : List RoutedHost) (hU : UniqueRouting E) :
    StableRegion (routedRegion E) := by
  apply stable_of_local_regions
  intro c
  rcases routed_region_local_star_eq E c with he | ⟨v,_,he⟩
  · refine ⟨(fun _ _ => False),stable_empty,?_⟩
    intro q hd
    exact ⟨he q hd,False.elim⟩
  · exact ⟨routedStarRegion E v,stable_routed_star E hU v,he⟩

/-- 由任意确定选路函数生成边表时，唯一性已证明，无额外几何分类假设。 -/
theorem stable_generated_routes (H : List HoneyHost) (choose : Point → Nat → Bool) :
    StableRegion (routedRegion (routeHostList H choose)) :=
  stable_routed_region _ (route_host_list_unique H choose)

theorem generated_routes_residual_eq (H : List HoneyHost) (choose : Point → Nat → Bool) (p : Point) :
    Uset (fun q => close (routedRegion (routeHostList H choose)) q.1 q.2) p ↔
      routedRegion (routeHostList H choose) p.1 p.2 :=
  residual_eq_of_stable _ (stable_generated_routes H choose) p

theorem generated_routes_candidate_eq (H : List HoneyHost) (choose : Point → Nat → Bool) (p : Point) :
    Cset (fun q => close (routedRegion (routeHostList H choose)) q.1 q.2) p ↔
      close (routedRegion (routeHostList H choose)) p.1 p.2 :=
  candidate_eq_close_of_stable _ (stable_generated_routes H choose) p

theorem scaled_vertices_separated (v w : Point) (hne : v≠w) :
    40 ≤ dT (scaledAnchor v) (scaledAnchor w) := by
  by_cases hd : dT (scaledAnchor v) (scaledAnchor w) ≤ 39
  · have hw := (within_iff_dT _ _ 39).mpr hd
    have he : v=w := by
      apply Prod.ext <;> simp only [within,scaledAnchor] at hw <;> omega
    exact False.elim (hne he)
  · omega

theorem isolated_vertex_host_separated (v a p : Point) (i : Nat) (hi : i<3)
    (hv0 : v≠a) (hv1 : v≠hostEnd a i) (hp : onScaledHost a i p) :
    20 ≤ dT (scaledAnchor v) p := by
  by_cases hd : dT (scaledAnchor v) p ≤ 19
  · have hw := (within_iff_dT _ _ 19).mpr hd
    obtain ⟨t,ht0,ht40,rfl⟩ := hp
    obtain ⟨vx,vy⟩ := v
    obtain ⟨ax,ay⟩ := a
    have hc : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hc with rfl | rfl | rfl <;>
      simp [within,scaledAnchor,hostPoint,hostEnd,hostStep,Prod.mk.injEq] at hv0 hv1 hw <;> omega
  · omega

theorem isolated_vertex_tube_separated (v a p : Point) (i : Nat) (hi : i<3)
    (hv0 : v≠a) (hv1 : v≠hostEnd a i) (hp : inHostTube a i p) :
    15 ≤ dT (scaledAnchor v) p := by
  obtain ⟨u,hu,hpu⟩ := hp
  have hs := isolated_vertex_host_separated v a u i hi hv0 hv1 hu
  have ht := dT_triangle (scaledAnchor v) p u
  omega

def isolatedRegion (I : List Point) : Region := fun x y =>
  ∃ v, v∈I ∧ (x,y)=scaledAnchor v

theorem stable_point_at (a : Point) : StableRegion (fun x y => (x,y)=a) := by
  obtain ⟨ax,ay⟩ := a
  intro x y
  simp only [allSix,close,Prod.mk.injEq]
  omega

theorem stable_isolated_region (I : List Point) : StableRegion (isolatedRegion I) := by
  apply stable_of_local_regions
  intro c
  classical
  by_cases h : ∃ v, v∈I ∧ dT c (scaledAnchor v) ≤ 2
  · obtain ⟨v,hv,hdv⟩ := h
    refine ⟨(fun x y => (x,y)=scaledAnchor v),stable_point_at _,?_⟩
    intro q hd
    constructor
    · rintro ⟨w,hw,hqw⟩
      have hdw : dT c (scaledAnchor w) ≤ 2 := by
        rw [← hqw]
        exact hd
      by_cases he : v=w
      · rw [he]
        exact hqw
      · have hs := scaled_vertices_separated v w he
        have hb := ball_diameter_bound c (scaledAnchor v) (scaledAnchor w) 2 hdv hdw
        omega
    · intro hq
      exact ⟨v,hv,hq⟩
  · refine ⟨(fun _ _ => False),stable_empty,?_⟩
    intro q hd
    constructor
    · rintro ⟨v,hv,hq⟩
      apply h
      refine ⟨v,hv,?_⟩
      rw [← hq]
      exact hd
    · exact False.elim

/-- 相距超过四的两个稳定区域，其并集仍稳定。 -/
theorem stable_separated_union (A B : Region) (hA : StableRegion A) (hB : StableRegion B)
    (hsep : ∀ p q : Point, A p.1 p.2 → B q.1 q.2 → 4 < dT p q) :
    StableRegion (fun x y => A x y ∨ B x y) := by
  apply stable_of_local_regions
  intro c
  classical
  by_cases ha : inBallOf (fun p => A p.1 p.2) c 2
  · have hb : ¬ inBallOf (fun p => B p.1 p.2) c 2 := by
      intro hb
      exact separated_regions_not_both_visible _ _ c 2 hsep ⟨ha,hb⟩
    refine ⟨A,hA,?_⟩
    intro q hd
    constructor
    · intro hq
      rcases hq with hq | hq
      · exact hq
      · exact False.elim (hb ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
    · exact Or.inl
  · refine ⟨B,hB,?_⟩
    intro q hd
    constructor
    · intro hq
      rcases hq with hq | hq
      · exact False.elim (ha ⟨q,hq,(within_iff_dT c q 2).mpr hd⟩)
      · exact hq
    · exact Or.inr

/-- 从给定顶点表中计算不关联任何宿主边的顶点。 -/
def isolatedVertices (V : List Point) (H : List HoneyHost) : List Point :=
  V.filter (fun v => H.all (fun e => decide (v≠e.start ∧ v≠e.finish)))

theorem mem_isolated_vertices (V : List Point) (H : List HoneyHost) (v : Point) :
    v∈isolatedVertices V H ↔ v∈V ∧ ∀ e, e∈H → v≠e.start ∧ v≠e.finish := by
  simp [isolatedVertices]

theorem generated_isolates_routes_separated (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (p q : Point)
    (hp : isolatedRegion (isolatedVertices V H) p.1 p.2)
    (hq : routedRegion (routeHostList H choose) q.1 q.2) : 15 ≤ dT p q := by
  obtain ⟨v,hv,hpv⟩ := hp
  change p=scaledAnchor v at hpv
  subst p
  obtain ⟨e,he,hq⟩ := hq
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp he
  have hi := ((mem_isolated_vertices V H v).mp hv).2 h hh
  exact isolated_vertex_tube_separated v h.start q h.direction.val h.direction.isLt
    hi.1 hi.2 (route_in_host_tube _ q hq)

def fullGeneratedRegion (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) : Region := fun x y =>
  isolatedRegion (isolatedVertices V H) x y ∨ routedRegion (routeHostList H choose) x y

theorem stable_full_generated_region (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) : StableRegion (fullGeneratedRegion V H choose) := by
  apply stable_separated_union _ _ (stable_isolated_region _) (stable_generated_routes H choose)
  intro p q hp hq
  have hs := generated_isolates_routes_separated V H choose p q hp hq
  omega

theorem full_generated_residual_eq (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (p : Point) :
    Uset (fun q => close (fullGeneratedRegion V H choose) q.1 q.2) p ↔
      fullGeneratedRegion V H choose p.1 p.2 :=
  residual_eq_of_stable _ (stable_full_generated_region V H choose) p

theorem full_generated_candidate_eq (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (p : Point) :
    Cset (fun q => close (fullGeneratedRegion V H choose) q.1 q.2) p ↔
      close (fullGeneratedRegion V H choose) p.1 p.2 :=
  candidate_eq_close_of_stable _ (stable_full_generated_region V H choose) p

theorem host_route_contains_endpoint (e : RoutedHost) (v : Point) (hv : hostIncident e.host v) :
    hostRoute e (scaledAnchor v) := by
  apply (host_route_endpoint_frame e v (scaledAnchor v) hv).mpr
  have hz : nodeLocal v (scaledAnchor v) = (0,0) := by simp [nodeLocal,scaledAnchor]
  rw [hz]
  have hi := node_slot_lt v e.host.direction.val e.host.direction.isLt
  have hc : nodeSlot v e.host.direction.val=0 ∨ nodeSlot v e.host.direction.val=1 ∨
      nodeSlot v e.host.direction.val=2 := by omega
  by_cases hd : e.detour=true <;> by_cases hs : v=e.host.start <;>
    rcases hc with hc | hc | hc <;>
    simp only [hc,mixedArm] <;> simp [endpointKind,hd,hs,routeVariant,finiteRay0,ray0,roofRegion,roofSegment]

theorem full_generated_contains_vertex (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (v : Point) (hv : v∈V) :
    fullGeneratedRegion V H choose (scaledAnchor v).1 (scaledAnchor v).2 := by
  classical
  by_cases hex : ∃ h, h∈H ∧ hostIncident h v
  · obtain ⟨h,hh,hinc⟩ := hex
    apply Or.inr
    exact ⟨⟨h,choose h.start h.direction.val⟩,List.mem_map.mpr ⟨h,hh,rfl⟩,
      host_route_contains_endpoint _ v hinc⟩
  · apply Or.inl
    refine ⟨v,?_,rfl⟩
    apply (mem_isolated_vertices V H v).mpr
    refine ⟨hv,?_⟩
    intro h hh
    constructor
    · intro he
      exact hex ⟨h,hh,Or.inl he⟩
    · intro he
      exact hex ⟨h,hh,Or.inr he⟩

/-- 完整区域等于所有给定顶点的放大像与边路径并集，不遗漏非孤立顶点。 -/
theorem full_generated_region_explicit_vertices (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (x y : Int) :
    fullGeneratedRegion V H choose x y ↔
      isolatedRegion V x y ∨ routedRegion (routeHostList H choose) x y := by
  constructor
  · intro hp
    rcases hp with ⟨v,hv,hp⟩ | hp
    · exact Or.inl ⟨v,((mem_isolated_vertices V H v).mp hv).1,hp⟩
    · exact Or.inr hp
  · intro hp
    rcases hp with ⟨v,hv,hp⟩ | hp
    · have hv' := full_generated_contains_vertex V H choose v hv
      rw [← hp] at hv'
      exact hv'
    · exact Or.inr hp


theorem within_node_local (v p q : Point) (r : Nat) :
    within (nodeLocal v p) (nodeLocal v q) r ↔ within p q r := by
  by_cases hc : color v=1 <;> simp only [nodeLocal,hc,ite_true,ite_false,within] <;> omega

theorem node_local_eq_zero (v p : Point) : nodeLocal v p=(0,0) ↔ p=scaledAnchor v := by
  obtain ⟨x,y⟩ := p
  by_cases hc : color v=1 <;>
    simp only [nodeLocal,hc,ite_true,ite_false,scaledAnchor,Prod.mk.injEq] <;> omega

theorem neighbor_within_one (p q : Point) (h : neighbor p q) : within p q 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [within] <;> omega

/-- 不同臂上相距至多一的点，至少一个是原点；两臂允许独立选择路径类型。 -/
theorem mixed_arms_unit_close (ks ls : Nat → RouteKind) (i j : Nat) (p q : Point)
    (hi : i<3) (hj : j<3) (hne : i≠j)
    (hp : mixedArm ks i p.1 p.2) (hq : mixedArm ls j q.1 q.2)
    (hw : within p q 1) : p=(0,0) ∨ q=(0,0) := by
  obtain ⟨px,py⟩ := p
  obtain ⟨qx,qy⟩ := q
  have hic : i=0 ∨ i=1 ∨ i=2 := by omega
  have hjc : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hic with rfl | rfl | rfl <;> rcases hjc with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · have heP := variant_envelope (ks 0) (px) (py) hp
    have heQ := variant_envelope (ls 1) (-qx-qy) (qx) hq
    simp only [within,Prod.mk.injEq] at hw ⊢
    omega
  · have heP := variant_envelope (ks 0) (px) (py) hp
    have heQ := variant_envelope (ls 2) (qy) (-qx-qy) hq
    simp only [within,Prod.mk.injEq] at hw ⊢
    omega
  · have heP := variant_envelope (ks 1) (-px-py) (px) hp
    have heQ := variant_envelope (ls 0) (qx) (qy) hq
    simp only [within,Prod.mk.injEq] at hw ⊢
    omega
  · exact False.elim (hne rfl)
  · have heP := variant_envelope (ks 1) (-px-py) (px) hp
    have heQ := variant_envelope (ls 2) (qy) (-qx-qy) hq
    simp only [within,Prod.mk.injEq] at hw ⊢
    omega
  · have heP := variant_envelope (ks 2) (py) (-px-py) hp
    have heQ := variant_envelope (ls 0) (qx) (qy) hq
    simp only [within,Prod.mk.injEq] at hw ⊢
    omega
  · have heP := variant_envelope (ks 2) (py) (-px-py) hp
    have heQ := variant_envelope (ls 1) (-qx-qy) (qx) hq
    simp only [within,Prod.mk.injEq] at hw ⊢
    omega
  · exact False.elim (hne rfl)

def hostKey (e : HoneyHost) : Point × Nat := (e.start,e.direction.val)

theorem shared_routes_unit_close (e f : RoutedHost) (v p q : Point)
    (he : hostIncident e.host v) (hf : hostIncident f.host v)
    (hne : hostKey e.host ≠ hostKey f.host)
    (hp : hostRoute e p) (hq : hostRoute f q) (hw : within p q 1) :
    p=scaledAnchor v ∨ q=scaledAnchor v := by
  have hslots : nodeSlot v e.host.direction.val ≠ nodeSlot v f.host.direction.val := by
    intro hh
    have hk := same_node_slot_key e.host f.host v he hf hh
    exact hne (Prod.ext hk.1 hk.2)
  have hpe := (host_route_endpoint_frame e v p he).mp hp
  have hqf := (host_route_endpoint_frame f v q hf).mp hq
  have hn := mixed_arms_unit_close (fun _ => endpointKind e v) (fun _ => endpointKind f v)
    _ _ (nodeLocal v p) (nodeLocal v q)
    (node_slot_lt v _ e.host.direction.isLt) (node_slot_lt v _ f.host.direction.isLt)
    hslots hpe hqf ((within_node_local v p q 1).mpr hw)
  rcases hn with hn | hn
  · exact Or.inl ((node_local_eq_zero v p).mp hn)
  · exact Or.inr ((node_local_eq_zero v q).mp hn)

theorem shared_routes_intersection (e f : RoutedHost) (v p : Point)
    (he : hostIncident e.host v) (hf : hostIncident f.host v)
    (hne : hostKey e.host ≠ hostKey f.host) (hp : hostRoute e p) (hq : hostRoute f p) :
    p=scaledAnchor v := by
  have hh := shared_routes_unit_close e f v p p he hf hne hp hq (by simp [within])
  rcases hh with hh | hh <;> exact hh

theorem hosts_disjoint_iff_no_common (e f : HoneyHost) :
    hostsDisjoint e.start f.start e.direction.val f.direction.val ↔
      ¬ ∃ v, hostIncident e v ∧ hostIncident f v := by
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ ⟨v,he,hf⟩
    rcases he with he | he <;> rcases hf with hf | hf
    · exact h0 (he.symm.trans hf)
    · exact h1 (he.symm.trans hf)
    · exact h2 (he.symm.trans hf)
    · exact h3 (he.symm.trans hf)
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro hh; exact h ⟨e.start,Or.inl rfl,Or.inl hh⟩
    · intro hh; exact h ⟨e.start,Or.inl rfl,Or.inr hh⟩
    · intro hh; exact h ⟨e.finish,Or.inr rfl,Or.inl hh⟩
    · intro hh; exact h ⟨e.finish,Or.inr rfl,Or.inr hh⟩

theorem near_routes_common_endpoint (e f : RoutedHost) (p q : Point)
    (hp : hostRoute e p) (hq : hostRoute f q) (hw : within p q 1) :
    ∃ v, hostIncident e.host v ∧ hostIncident f.host v := by
  classical
  by_cases h : ∃ v, hostIncident e.host v ∧ hostIncident f.host v
  · exact h
  · have hd := (hosts_disjoint_iff_no_common e.host f.host).mpr h
    have hs := disjoint_host_tubes_separated e.host.start f.host.start p q
      e.host.direction.val f.host.direction.val e.host.direction.isLt f.host.direction.isLt hd
      (route_in_host_tube e p hp) (route_in_host_tube f q hq)
    have hb := (within_iff_dT p q 1).mp hw
    omega

/-- 任意两条不同宿主路径的交点只能是共同宿主端点的放大像。 -/
theorem distinct_routes_intersection (e f : RoutedHost) (p : Point)
    (hne : hostKey e.host ≠ hostKey f.host) (hp : hostRoute e p) (hq : hostRoute f p) :
    ∃ v, hostIncident e.host v ∧ hostIncident f.host v ∧ p=scaledAnchor v := by
  obtain ⟨v,he,hf⟩ := near_routes_common_endpoint e f p p hp hq (by simp [within])
  exact ⟨v,he,hf,shared_routes_intersection e f v p he hf hne hp hq⟩

/-- 跨宿主路径的单位邻接只能接触共同宿主端点。 -/
theorem distinct_routes_adjacency (e f : RoutedHost) (p q : Point)
    (hne : hostKey e.host ≠ hostKey f.host) (hp : hostRoute e p) (hq : hostRoute f q)
    (hadj : neighbor p q) :
    ∃ v, hostIncident e.host v ∧ hostIncident f.host v ∧
      (p=scaledAnchor v ∨ q=scaledAnchor v) := by
  have hw := neighbor_within_one p q hadj
  obtain ⟨v,he,hf⟩ := near_routes_common_endpoint e f p q hp hq hw
  exact ⟨v,he,hf,shared_routes_unit_close e f v p q he hf hne hp hq hw⟩

theorem isolated_scaled_vertices_not_adjacent (v w : Point) (hne : v≠w) :
    ¬ neighbor (scaledAnchor v) (scaledAnchor w) := by
  intro h
  have hs := scaled_vertices_separated v w hne
  have hd := (within_iff_dT _ _ 1).mp (neighbor_within_one _ _ h)
  omega

theorem generated_isolate_route_not_adjacent (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (p q : Point)
    (hp : isolatedRegion (isolatedVertices V H) p.1 p.2)
    (hq : routedRegion (routeHostList H choose) q.1 q.2) : ¬ neighbor p q := by
  intro h
  have hs := generated_isolates_routes_separated V H choose p q hp hq
  have hd := (within_iff_dT _ _ 1).mp (neighbor_within_one _ _ h)
  omega

theorem same_key_choice_route_iff (e f : RoutedHost) (p : Point)
    (hk : hostKey e.host=hostKey f.host) (hc : e.detour=f.detour) :
    hostRoute e p ↔ hostRoute f p := by
  have hs := congrArg Prod.fst hk
  have hd := congrArg Prod.snd hk
  change e.host.start=f.host.start at hs
  change e.host.direction.val=f.host.direction.val at hd
  simp only [hostRoute,hs,hd,hc]

/-- 整个边路径并集的每条诱导邻接都能归入某一条生成路径。 -/
theorem routed_neighbor_in_one_path (E : List RoutedHost) (hU : UniqueRouting E) (p q : Point)
    (hp : routedRegion E p.1 p.2) (hq : routedRegion E q.1 q.2) (hadj : neighbor p q) :
    ∃ e, e∈E ∧ hostRoute e p ∧ hostRoute e q := by
  obtain ⟨e,he,hp⟩ := hp
  obtain ⟨f,hf,hq⟩ := hq
  classical
  by_cases hk : hostKey e.host=hostKey f.host
  · have hs := congrArg Prod.fst hk
    have hd := congrArg Prod.snd hk
    have hc := hU e he f hf hs hd
    exact ⟨f,hf,(same_key_choice_route_iff e f p hk hc).mp hp,hq⟩
  · obtain ⟨v,hve,hvf,hend⟩ := distinct_routes_adjacency e f p q hk hp hq hadj
    rcases hend with hpv | hqv
    · refine ⟨f,hf,?_,hq⟩
      rw [hpv]
      exact host_route_contains_endpoint f v hvf
    · refine ⟨e,he,hp,?_⟩
      rw [hqv]
      exact host_route_contains_endpoint e v hve

/-- 含孤立顶点的完整点集也不产生无法归入生成路径的邻接边。 -/
theorem full_generated_neighbor_in_one_path (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (p q : Point)
    (hp : fullGeneratedRegion V H choose p.1 p.2)
    (hq : fullGeneratedRegion V H choose q.1 q.2) (hadj : neighbor p q) :
    ∃ e, e∈routeHostList H choose ∧ hostRoute e p ∧ hostRoute e q := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · obtain ⟨v,_,hp⟩ := hp
    obtain ⟨w,_,hq⟩ := hq
    change p=scaledAnchor v at hp
    change q=scaledAnchor w at hq
    subst p
    subst q
    by_cases hvw : v=w
    · subst w
      exact False.elim (neighbor_ne _ _ hadj rfl)
    · exact False.elim (isolated_scaled_vertices_not_adjacent v w hvw hadj)
  · exact False.elim (generated_isolate_route_not_adjacent V H choose p q hp hq hadj)
  · have hs := generated_isolates_routes_separated V H choose q p hq hp
    rw [dT_symmetric q p] at hs
    have hd := (within_iff_dT p q 1).mp (neighbor_within_one p q hadj)
    omega
  · exact routed_neighbor_in_one_path _ (route_host_list_unique H choose) p q hp hq hadj


/-- 规范绕路沿路径长度的整数参数，合法范围为 0..45。 -/
def roofParam (t : Int) : Point :=
  if t≤15 then (t,0)
  else if t≤20 then (15,t-15)
  else if t≤25 then (t-5,5)
  else if t≤30 then (t-5,30-t)
  else (t-5,0)

theorem roof_param_spec (t : Int) (h0 : 0≤t) (h45 : t≤45) :
    (0≤t ∧ t≤15 ∧ roofParam t=(t,0)) ∨
    (15≤t ∧ t≤20 ∧ roofParam t=(15,t-15)) ∨
    (20≤t ∧ t≤25 ∧ roofParam t=(t-5,5)) ∨
    (25≤t ∧ t≤30 ∧ roofParam t=(t-5,30-t)) ∨
    (30≤t ∧ t≤45 ∧ roofParam t=(t-5,0)) := by
  by_cases h15 : t≤15
  · exact Or.inl ⟨h0,h15,by simp [roofParam,h15]⟩
  · by_cases h20 : t≤20
    · exact Or.inr (Or.inl ⟨by omega,h20,by simp [roofParam,h15,h20]⟩)
    · by_cases h25 : t≤25
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,h25,by simp [roofParam,h15,h20,h25]⟩))
      · by_cases h30 : t≤30
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h30,by simp [roofParam,h15,h20,h25,h30]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,h45,by simp [roofParam,h15,h20,h25,h30]⟩)))

theorem roof_region_iff_parameter (p : Point) :
    roofRegion p.1 p.2 ↔ ∃ t : Int, 0≤t ∧ t≤45 ∧ p=roofParam t := by
  obtain ⟨x,y⟩ := p
  constructor
  · intro hp
    rcases hp with hp | hp | hp | hp | hp
    · simp only [roofSegment] at hp
      refine ⟨x,by omega,by omega,?_⟩
      have ht := roof_param_spec (x) (by omega) (by omega)
      rcases ht with ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ <;>
        rw [he] <;> simp [Prod.mk.injEq] <;> omega
    · simp only [roofSegment] at hp
      refine ⟨y+15,by omega,by omega,?_⟩
      have ht := roof_param_spec (y+15) (by omega) (by omega)
      rcases ht with ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ <;>
        rw [he] <;> simp [Prod.mk.injEq] <;> omega
    · simp only [roofSegment] at hp
      refine ⟨x+5,by omega,by omega,?_⟩
      have ht := roof_param_spec (x+5) (by omega) (by omega)
      rcases ht with ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ <;>
        rw [he] <;> simp [Prod.mk.injEq] <;> omega
    · simp only [roofSegment] at hp
      refine ⟨x+5,by omega,by omega,?_⟩
      have ht := roof_param_spec (x+5) (by omega) (by omega)
      rcases ht with ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ <;>
        rw [he] <;> simp [Prod.mk.injEq] <;> omega
    · simp only [roofSegment] at hp
      refine ⟨x+5,by omega,by omega,?_⟩
      have ht := roof_param_spec (x+5) (by omega) (by omega)
      rcases ht with ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ <;>
        rw [he] <;> simp [Prod.mk.injEq] <;> omega
  · rintro ⟨t,h0,h45,hp⟩
    have ht := roof_param_spec t h0 h45
    rcases ht with ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ | ⟨hl,hu,he⟩ <;>
      rw [he] at hp <;>
      simp only [Prod.mk.injEq] at hp <;>
      simp only [roofRegion,roofSegment] <;> omega

theorem roof_param_injective (s t : Int) (hs0 : 0≤s) (hs45 : s≤45)
    (ht0 : 0≤t) (ht45 : t≤45) (h : roofParam s=roofParam t) : s=t := by
  have hsp := roof_param_spec s hs0 hs45
  have htp := roof_param_spec t ht0 ht45
  rcases hsp with ⟨sl,su,heS⟩ | ⟨sl,su,heS⟩ | ⟨sl,su,heS⟩ | ⟨sl,su,heS⟩ | ⟨sl,su,heS⟩ <;>
    rcases htp with ⟨tl,tu,heT⟩ | ⟨tl,tu,heT⟩ | ⟨tl,tu,heT⟩ | ⟨tl,tu,heT⟩ | ⟨tl,tu,heT⟩ <;>
    simp only [heS,heT,Prod.mk.injEq] at h <;> omega

theorem roof_param_neighbor (s t : Int) (hs0 : 0≤s) (hs45 : s≤45)
    (ht0 : 0≤t) (ht45 : t≤45) :
    neighbor (roofParam s) (roofParam t) ↔ s+1=t ∨ t+1=s := by
  have hsp := roof_param_spec s hs0 hs45
  have htp := roof_param_spec t ht0 ht45
  rcases hsp with ⟨sl,su,heS⟩ | ⟨sl,su,heS⟩ | ⟨sl,su,heS⟩ | ⟨sl,su,heS⟩ | ⟨sl,su,heS⟩ <;>
    rcases htp with ⟨tl,tu,heT⟩ | ⟨tl,tu,heT⟩ | ⟨tl,tu,heT⟩ | ⟨tl,tu,heT⟩ | ⟨tl,tu,heT⟩ <;>
    simp [heS,heT,neighbor,Prod.mk.injEq] <;> omega

def routeSteps (detour : Bool) : Nat := if detour then 45 else 40
def canonicalRoutePoint (detour : Bool) (t : Nat) : Point :=
  if detour then roofParam (t : Int) else ((t : Int),0)
def canonicalRouteMember (detour : Bool) (p : Point) : Prop :=
  routeVariant (if detour then .forward else .straight) p.1 p.2

theorem canonical_route_iff_parameter (b : Bool) (p : Point) :
    canonicalRouteMember b p ↔ ∃ t : Nat, t≤routeSteps b ∧ p=canonicalRoutePoint b t := by
  cases b with
  | false =>
    obtain ⟨x,y⟩ := p
    change ((0≤x ∧ y=0) ∧ x≤40) ↔ ∃ t : Nat, t≤40 ∧ (x,y)=((t : Int),0)
    constructor
    · rintro ⟨⟨hx,hy⟩,hx40⟩
      refine ⟨x.toNat,by omega,?_⟩
      exact Prod.ext (by omega) hy
    · rintro ⟨t,ht,hp⟩
      simp only [Prod.mk.injEq] at hp
      omega
  | true =>
    change roofRegion p.1 p.2 ↔ ∃ t : Nat, t≤45 ∧ p=roofParam (t : Int)
    rw [roof_region_iff_parameter]
    constructor
    · rintro ⟨t,h0,h45,hp⟩
      refine ⟨t.toNat,by omega,?_⟩
      have he : (t.toNat : Int)=t := by omega
      rw [he]
      exact hp
    · rintro ⟨t,ht,hp⟩
      exact ⟨(t : Int),by omega,by omega,hp⟩

theorem canonical_route_injective (b : Bool) (s t : Nat)
    (hs : s≤routeSteps b) (ht : t≤routeSteps b)
    (he : canonicalRoutePoint b s=canonicalRoutePoint b t) : s=t := by
  cases b with
  | false =>
    simp [canonicalRoutePoint,Prod.mk.injEq] at he
    omega
  | true =>
    change s≤45 at hs
    change t≤45 at ht
    have hh := roof_param_injective (s : Int) (t : Int) (by omega) (by omega)
      (by omega) (by omega) he
    omega

theorem canonical_route_neighbor (b : Bool) (s t : Nat)
    (hs : s≤routeSteps b) (ht : t≤routeSteps b) :
    neighbor (canonicalRoutePoint b s) (canonicalRoutePoint b t) ↔ s+1=t ∨ t+1=s := by
  cases b with
  | false =>
    simp [canonicalRoutePoint,neighbor,Prod.mk.injEq] <;> omega
  | true =>
    change s≤45 at hs
    change t≤45 at ht
    have hh := roof_param_neighbor (s : Int) (t : Int) (by omega) (by omega)
      (by omega) (by omega)
    change neighbor (roofParam (s : Int)) (roofParam (t : Int)) ↔ s+1=t ∨ t+1=s
    exact hh.trans (by omega)

theorem canonical_route_start (b : Bool) : canonicalRoutePoint b 0=(0,0) := by
  cases b <;> decide

theorem canonical_route_finish (b : Bool) : canonicalRoutePoint b (routeSteps b)=(40,0) := by
  cases b <;> decide

theorem neighbor_iff_within_ne (p q : Point) : neighbor p q ↔ within p q 1 ∧ p≠q := by
  constructor
  · intro h
    exact ⟨neighbor_within_one p q h,fun he => neighbor_ne p q h he.symm⟩
  · obtain ⟨x,y⟩ := p
    obtain ⟨u,v⟩ := q
    intro h
    simp only [Ne,neighbor,within,Prod.mk.injEq] at h ⊢
    omega

theorem host_placed_eq_iff (a p q : Point) (i : Nat) (hi : i<3) :
    hostPlaced a i p=hostPlaced a i q ↔ p=q := by
  constructor
  · intro h
    have hh := congrArg (hostLocal a i) h
    simpa only [host_local_placed a p i hi,host_local_placed a q i hi] using hh
  · intro h
    rw [h]

theorem neighbor_host_placed_iff (a p q : Point) (i : Nat) (hi : i<3) :
    neighbor (hostPlaced a i p) (hostPlaced a i q) ↔ neighbor p q := by
  have hw : within (hostPlaced a i p) (hostPlaced a i q) 1 ↔ within p q 1 :=
    (within_shift (scaledAnchor a) (orientPoint i p) (orientPoint i q) 1).trans
      (within_orient p q i 1 hi)
  simp only [neighbor_iff_within_ne,Ne,hw,host_placed_eq_iff a p q i hi]

def routeVertex (e : RoutedHost) (t : Nat) : Point :=
  hostPlaced e.host.start e.host.direction.val (canonicalRoutePoint e.detour t)

theorem host_route_iff_vertex (e : RoutedHost) (p : Point) :
    hostRoute e p ↔ ∃ t : Nat, t≤routeSteps e.detour ∧ p=routeVertex e t := by
  rw [host_route_iff_local]
  change canonicalRouteMember e.detour (hostLocal e.host.start e.host.direction.val p) ↔ _
  rw [canonical_route_iff_parameter]
  constructor
  · rintro ⟨t,ht,hp⟩
    refine ⟨t,ht,?_⟩
    unfold routeVertex
    rw [← hp]
    exact (host_placed_local _ p _ e.host.direction.isLt).symm
  · rintro ⟨t,ht,hp⟩
    refine ⟨t,ht,?_⟩
    rw [hp]
    exact host_local_placed _ _ _ e.host.direction.isLt

theorem route_vertex_injective (e : RoutedHost) (s t : Nat)
    (hs : s≤routeSteps e.detour) (ht : t≤routeSteps e.detour)
    (he : routeVertex e s=routeVertex e t) : s=t :=
  canonical_route_injective e.detour s t hs ht
    ((host_placed_eq_iff _ _ _ _ e.host.direction.isLt).mp he)

theorem route_vertex_neighbor (e : RoutedHost) (s t : Nat)
    (hs : s≤routeSteps e.detour) (ht : t≤routeSteps e.detour) :
    neighbor (routeVertex e s) (routeVertex e t) ↔ s+1=t ∨ t+1=s := by
  unfold routeVertex
  rw [neighbor_host_placed_iff _ _ _ _ e.host.direction.isLt]
  exact canonical_route_neighbor e.detour s t hs ht

theorem route_vertex_start (e : RoutedHost) : routeVertex e 0=scaledAnchor e.host.start := by
  unfold routeVertex
  rw [canonical_route_start,host_placed_baseline _ _ 0 e.host.direction.isLt]
  simp [hostPoint,scaledAnchor]

theorem route_vertex_finish (e : RoutedHost) :
    routeVertex e (routeSteps e.detour)=scaledAnchor e.host.finish := by
  unfold routeVertex
  rw [canonical_route_finish,host_placed_baseline _ _ 40 e.host.direction.isLt]
  apply Prod.ext <;> simp only [hostPoint,scaledAnchor,HoneyHost.finish,hostEnd] <;> omega

/-- 不同宿主边的路径内部顶点不能落在另一条路径上。 -/
theorem route_interior_not_on_other (e f : RoutedHost) (t : Nat)
    (hne : hostKey e.host≠hostKey f.host) (h0 : 0<t) (ht : t<routeSteps e.detour) :
    ¬ hostRoute f (routeVertex e t) := by
  intro hf
  have he : hostRoute e (routeVertex e t) :=
    (host_route_iff_vertex e _).mpr ⟨t,Nat.le_of_lt ht,rfl⟩
  obtain ⟨v,hv,_,hp⟩ := distinct_routes_intersection e f _ hne he hf
  rcases hv with hv | hv
  · have hh : routeVertex e t=routeVertex e 0 := by
      rw [route_vertex_start]
      rw [hv] at hp
      exact hp
    have hindex := route_vertex_injective e t 0 (Nat.le_of_lt ht) (Nat.zero_le _) hh
    omega
  · have hh : routeVertex e t=routeVertex e (routeSteps e.detour) := by
      rw [route_vertex_finish]
      rw [hv] at hp
      exact hp
    have hindex := route_vertex_injective e t _ (Nat.le_of_lt ht) (Nat.le_refl _) hh
    omega

/-- 完整构造的三角格诱导边精确等于各生成路径的连续参数点对。 -/
theorem full_generated_edge_iff_parameter_steps (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (p q : Point) :
    (fullGeneratedRegion V H choose p.1 p.2 ∧
      fullGeneratedRegion V H choose q.1 q.2 ∧ neighbor p q) ↔
    ∃ e, e∈routeHostList H choose ∧ ∃ s t : Nat,
      s≤routeSteps e.detour ∧ t≤routeSteps e.detour ∧
      p=routeVertex e s ∧ q=routeVertex e t ∧ (s+1=t ∨ t+1=s) := by
  constructor
  · rintro ⟨hp,hq,hadj⟩
    obtain ⟨e,he,hpe,hqe⟩ := full_generated_neighbor_in_one_path V H choose p q hp hq hadj
    obtain ⟨s,hs,hps⟩ := (host_route_iff_vertex e p).mp hpe
    obtain ⟨t,ht,hqt⟩ := (host_route_iff_vertex e q).mp hqe
    refine ⟨e,he,s,t,hs,ht,hps,hqt,?_⟩
    rw [hps,hqt] at hadj
    exact (route_vertex_neighbor e s t hs ht).mp hadj
  · rintro ⟨e,he,s,t,hs,ht,hps,hqt,hstep⟩
    have hp : hostRoute e p := (host_route_iff_vertex e p).mpr ⟨s,hs,hps⟩
    have hq : hostRoute e q := (host_route_iff_vertex e q).mpr ⟨t,ht,hqt⟩
    refine ⟨Or.inr ⟨e,he,hp⟩,Or.inr ⟨e,he,hq⟩,?_⟩
    rw [hps,hqt]
    exact (route_vertex_neighbor e s t hs ht).mpr hstep

/-- 对区域的真实三角格边作顶点覆盖。 -/
def RegionVertexCover (A : Region) (Z : List Point) : Prop :=
  ∀ p q, A p.1 p.2 → A q.1 q.2 → neighbor p q → p ∈ Z ∨ q ∈ Z

def routeSelected (e : RoutedHost) (Z : List Point) : List Nat :=
  (List.range (routeSteps e.detour + 1)).filter (fun i => decide (routeVertex e i ∈ Z))

theorem mem_route_selected (e : RoutedHost) (Z : List Point) (i : Nat) :
    i ∈ routeSelected e Z ↔ i ≤ routeSteps e.detour ∧ routeVertex e i ∈ Z := by
  simp [routeSelected, Nat.lt_succ_iff]

theorem route_selected_nodup (e : RoutedHost) (Z : List Point) :
    (routeSelected e Z).Nodup := by
  exact List.Sublist.nodup (List.filter_sublist) List.nodup_range

theorem generated_cover_selects_successive (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (Z : List Point)
    (hc : RegionVertexCover (fullGeneratedRegion V H choose) Z)
    (e : RoutedHost) (he : e ∈ routeHostList H choose)
    (i : Nat) (hi : i < routeSteps e.detour) :
    i ∈ routeSelected e Z ∨ i+1 ∈ routeSelected e Z := by
  have hs : i ≤ routeSteps e.detour := by omega
  have ht : i+1 ≤ routeSteps e.detour := by omega
  have hedge := (full_generated_edge_iff_parameter_steps V H choose
    (routeVertex e i) (routeVertex e (i+1))).mpr
    ⟨e,he,i,i+1,hs,ht,rfl,rfl,Or.inl rfl⟩
  rcases hc _ _ hedge.1 hedge.2.1 hedge.2.2 with hp | hq
  · exact Or.inl ((mem_route_selected e Z i).mpr ⟨hs,hp⟩)
  · exact Or.inr ((mem_route_selected e Z (i+1)).mpr ⟨ht,hq⟩)

/-- 只对奇数长度路径建立旧计数接口；直线路径长40，不适用。 -/
def generatedOddPathCover (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (Z : List Point)
    (hc : RegionVertexCover (fullGeneratedRegion V H choose) Z)
    (e : RoutedHost) (he : e ∈ routeHostList H choose)
    (r : Nat) (hlen : routeSteps e.detour = 2*r+1) : PathCover where
  r := r
  y := routeSelected e Z
  hnd := route_selected_nodup e Z
  hcov := by
    intro i hi
    apply generated_cover_selects_successive V H choose Z hc e he i
    omega

theorem generated_odd_internal_lower (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (Z : List Point)
    (hc : RegionVertexCover (fullGeneratedRegion V H choose) Z)
    (e : RoutedHost) (he : e ∈ routeHostList H choose)
    (r : Nat) (hlen : routeSteps e.detour = 2*r+1) :
    r ≤ (Yint r (routeSelected e Z)).length := by
  exact (generatedOddPathCover V H choose Z hc e he r hlen).toCert.h_ge

theorem generated_odd_internal_extra (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (Z : List Point)
    (hc : RegionVertexCover (fullGeneratedRegion V H choose) Z)
    (e : RoutedHost) (he : e ∈ routeHostList H choose)
    (r : Nat) (hlen : routeSteps e.detour = 2*r+1)
    (hstart : scaledAnchor e.host.start ∉ Z)
    (hfinish : scaledAnchor e.host.finish ∉ Z) :
    r+1 ≤ (Yint r (routeSelected e Z)).length := by
  let pc := generatedOddPathCover V H choose Z hc e he r hlen
  apply path_internal_ge_endpoints r (routeSelected e Z) pc.hnd pc.hcov
  · intro h
    have hh := ((mem_route_selected e Z 0).mp h).2
    rw [route_vertex_start] at hh
    exact hstart hh
  · intro h
    have hh := ((mem_route_selected e Z (2*r+1)).mp h).2
    rw [← hlen, route_vertex_finish] at hh
    exact hfinish hh

theorem detour_steps_odd (e : RoutedHost) (h : e.detour = true) :
    routeSteps e.detour = 2*22+1 := by
  simp [routeSteps,h]

/-- 有界参数上的单射足以保证映射后的点列表无重复。 -/
theorem nodup_map_on_members {α β : Type} (f : α → β) :
    ∀ l : List α, l.Nodup →
      (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hn, hi => by
      have hp := List.pairwise_cons.mp hn
      apply List.pairwise_cons.mpr
      constructor
      · intro x hx heq
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
        exact (hp.1 b hb) (hi a (by simp) b (by simp [hb]) heq)
      · exact nodup_map_on_members f l hp.2 (by
          intro x hx y hy heq
          exact hi x (by simp [hx]) y (by simp [hy]) heq)

def routeInternalPoints (e : RoutedHost) (Z : List Point) (r : Nat) : List Point :=
  (Yint r (routeSelected e Z)).map (routeVertex e)

theorem mem_route_internal_points (e : RoutedHost) (Z : List Point) (r : Nat) (p : Point) :
    p ∈ routeInternalPoints e Z r ↔
      ∃ i, i ≤ routeSteps e.detour ∧ routeVertex e i ∈ Z ∧
        1 ≤ i ∧ i ≤ 2*r ∧ routeVertex e i = p := by
  simp only [routeInternalPoints,List.mem_map,Yint,List.mem_filter,
    mem_route_selected,internalF,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨⟨hi,hz⟩,hl,hr⟩,he⟩
    exact ⟨i,hi,hz,hl,hr,he⟩
  · rintro ⟨i,hi,hz,hl,hr,he⟩
    exact ⟨i,⟨⟨hi,hz⟩,hl,hr⟩,he⟩

theorem route_internal_points_length (e : RoutedHost) (Z : List Point) (r : Nat) :
    (routeInternalPoints e Z r).length = (Yint r (routeSelected e Z)).length := by
  simp [routeInternalPoints]

theorem route_internal_points_nodup (e : RoutedHost) (Z : List Point) (r : Nat) :
    (routeInternalPoints e Z r).Nodup := by
  apply nodup_map_on_members
  · exact List.Sublist.nodup (List.filter_sublist) (route_selected_nodup e Z)
  · intro a ha b hb heq
    have ha' := ((List.mem_filter.mp ha).1)
    have hb' := ((List.mem_filter.mp hb).1)
    exact route_vertex_injective e a b ((mem_route_selected e Z a).mp ha').1
      ((mem_route_selected e Z b).mp hb').1 heq

theorem route_internal_points_subset (e : RoutedHost) (Z : List Point) (r : Nat) :
    routeInternalPoints e Z r ⊆ Z := by
  intro p hp
  obtain ⟨i,_,hz,_,_,he⟩ := (mem_route_internal_points e Z r p).mp hp
  rw [← he]
  exact hz

theorem route_internal_points_disjoint (e f : RoutedHost) (Z W : List Point)
    (r s : Nat) (hne : hostKey e.host ≠ hostKey f.host)
    (hlen : routeSteps e.detour = 2*r+1) :
    ∀ p, p ∈ routeInternalPoints e Z r → p ∉ routeInternalPoints f W s := by
  intro p hp hq
  obtain ⟨i,_,_,hi,hr,he⟩ := (mem_route_internal_points e Z r p).mp hp
  obtain ⟨j,hj,_,_,_,hf⟩ := (mem_route_internal_points f W s p).mp hq
  have hroute : hostRoute f (routeVertex e i) := by
    apply (host_route_iff_vertex f _).mpr
    exact ⟨j,hj,he.trans hf.symm⟩
  exact route_interior_not_on_other e f i hne (by omega) (by omega) hroute

theorem generated_odd_actual_internal_lower (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (Z : List Point)
    (hc : RegionVertexCover (fullGeneratedRegion V H choose) Z)
    (e : RoutedHost) (he : e ∈ routeHostList H choose)
    (r : Nat) (hlen : routeSteps e.detour = 2*r+1) :
    r ≤ (routeInternalPoints e Z r).length := by
  rw [route_internal_points_length]
  exact generated_odd_internal_lower V H choose Z hc e he r hlen

theorem generated_odd_actual_internal_extra (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (Z : List Point)
    (hc : RegionVertexCover (fullGeneratedRegion V H choose) Z)
    (e : RoutedHost) (he : e ∈ routeHostList H choose)
    (r : Nat) (hlen : routeSteps e.detour = 2*r+1)
    (hstart : scaledAnchor e.host.start ∉ Z)
    (hfinish : scaledAnchor e.host.finish ∉ Z) :
    r+1 ≤ (routeInternalPoints e Z r).length := by
  rw [route_internal_points_length]
  exact generated_odd_internal_extra V H choose Z hc e he r hlen hstart hfinish

/-- 不相交的无重复列表合并后仍无重复。 -/
theorem disjoint_family_flatMap_nodup {α β : Type} (E : List α) (f : α → List β)
    (hn : ∀ e, e ∈ E → (f e).Nodup)
    (hd : E.Pairwise (fun e g => ∀ p, p ∈ f e → p ∉ f g)) :
    (E.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨hn, ?_⟩
  exact hd.imp (by
    intro e g h p hp q hq heq
    exact h p hp (heq ▸ hq))

theorem disjoint_family_total_le {α : Type} (E : List α) (f : α → List Point)
    (Z : List Point) (hZ : Z.Nodup)
    (hn : ∀ e, e ∈ E → (f e).Nodup)
    (hd : E.Pairwise (fun e g => ∀ p, p ∈ f e → p ∉ f g))
    (hs : ∀ e, e ∈ E → f e ⊆ Z) :
    (E.map (fun e => (f e).length)).sum ≤ Z.length := by
  rw [← List.length_flatMap]
  apply length_le_of_subset (disjoint_family_flatMap_nodup E f hn hd) _ hZ
  intro p hp
  obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp hp
  exact hs e he hp

theorem sum_map_le_on_members {α : Type} (E : List α) (f g : α → Nat)
    (h : ∀ e, e ∈ E → f e ≤ g e) : (E.map f).sum ≤ (E.map g).sum := by
  induction E with
  | nil => simp
  | cons e E ih =>
      have ha := h e (by simp)
      have hb := ih (by intro a hm; exact h a (by simp [hm]))
      simp only [List.map_cons,List.sum_cons]
      omega

theorem odd_route_internal_family_disjoint (E : List RoutedHost) (Z : List Point)
    (r : RoutedHost → Nat)
    (hk : E.Pairwise (fun e f => hostKey e.host ≠ hostKey f.host))
    (hl : ∀ e, e ∈ E → routeSteps e.detour = 2*r e+1) :
    E.Pairwise (fun e f => ∀ p, p ∈ routeInternalPoints e Z (r e) →
      p ∉ routeInternalPoints f Z (r f)) := by
  apply hk.imp_of_mem
  intro e f he _ hkey
  exact route_internal_points_disjoint e f Z Z (r e) (r f) hkey (hl e he)

theorem odd_route_internal_family_total_le (E : List RoutedHost) (Z : List Point)
    (r : RoutedHost → Nat) (hZ : Z.Nodup)
    (hk : E.Pairwise (fun e f => hostKey e.host ≠ hostKey f.host))
    (hl : ∀ e, e ∈ E → routeSteps e.detour = 2*r e+1) :
    (E.map (fun e => (routeInternalPoints e Z (r e)).length)).sum ≤ Z.length := by
  exact disjoint_family_total_le E (fun e => routeInternalPoints e Z (r e)) Z hZ
    (fun e _ => route_internal_points_nodup e Z (r e))
    (odd_route_internal_family_disjoint E Z r hk hl)
    (fun e _ => route_internal_points_subset e Z (r e))

def oddRouteCost (e : RoutedHost) (Z : List Point) (r : Nat) : Nat :=
  r + if scaledAnchor e.host.start ∉ Z ∧ scaledAnchor e.host.finish ∉ Z then 1 else 0

theorem generated_odd_route_cost_le (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (Z : List Point)
    (hc : RegionVertexCover (fullGeneratedRegion V H choose) Z)
    (e : RoutedHost) (he : e ∈ routeHostList H choose)
    (r : Nat) (hl : routeSteps e.detour = 2*r+1) :
    oddRouteCost e Z r ≤ (routeInternalPoints e Z r).length := by
  by_cases h : scaledAnchor e.host.start ∉ Z ∧ scaledAnchor e.host.finish ∉ Z
  · simp only [oddRouteCost,if_pos h]
    exact generated_odd_actual_internal_extra V H choose Z hc e he r hl h.1 h.2
  · simp only [oddRouteCost,if_neg h,Nat.add_zero]
    exact generated_odd_actual_internal_lower V H choose Z hc e he r hl

/-- 已生成的互异奇数宿主路径：基线成本及未选两端的额外成本合计不超过真实覆盖。 -/
theorem generated_odd_family_cost_le (V : List Point) (H : List HoneyHost)
    (choose : Point → Nat → Bool) (Z : List Point)
    (hc : RegionVertexCover (fullGeneratedRegion V H choose) Z) (hZ : Z.Nodup)
    (E : List RoutedHost) (r : RoutedHost → Nat)
    (hE : ∀ e, e ∈ E → e ∈ routeHostList H choose)
    (hk : E.Pairwise (fun e f => hostKey e.host ≠ hostKey f.host))
    (hl : ∀ e, e ∈ E → routeSteps e.detour = 2*r e+1) :
    (E.map (fun e => oddRouteCost e Z (r e))).sum ≤ Z.length := by
  have ha := sum_map_le_on_members E (fun e => oddRouteCost e Z (r e))
    (fun e => (routeInternalPoints e Z (r e)).length)
    (fun e he => generated_odd_route_cost_le V H choose Z hc e (hE e he) (r e) (hl e he))
  have hb := odd_route_internal_family_total_le E Z r hZ hk hl
  omega

/-- 有限简单路径：有效参数不重复，连续参数相邻；不在此结构中要求诱导性。 -/
structure FiniteSimplePath where
  steps : Nat
  vertex : Nat → Point
  injective : ∀ s t, s ≤ steps → t ≤ steps → vertex s = vertex t → s = t
  successive : ∀ i, i < steps → neighbor (vertex i) (vertex (i+1))

theorem neighbor_symmetry (p q : Point) (h : neighbor p q) : neighbor q p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [neighbor,Prod.mk.injEq] at h ⊢
  omega

def hostSimplePath (e : RoutedHost) : FiniteSimplePath where
  steps := routeSteps e.detour
  vertex := routeVertex e
  injective := route_vertex_injective e
  successive := by
    intro i hi
    exact (route_vertex_neighbor e i (i+1) (by omega) (by omega)).mpr (Or.inl rfl)

def reverseSimplePath (P : FiniteSimplePath) : FiniteSimplePath where
  steps := P.steps
  vertex := fun i => P.vertex (P.steps-i)
  injective := by
    intro s t hs ht he
    have hh := P.injective (P.steps-s) (P.steps-t) (by omega) (by omega) he
    omega
  successive := by
    intro i hi
    have hh := P.successive (P.steps-(i+1)) (by omega)
    have he : P.steps-(i+1)+1=P.steps-i := by omega
    rw [he] at hh
    exact neighbor_symmetry _ _ hh

theorem reverse_simple_start (P : FiniteSimplePath) :
    (reverseSimplePath P).vertex 0 = P.vertex P.steps := by
  simp [reverseSimplePath]

theorem reverse_simple_finish (P : FiniteSimplePath) :
    (reverseSimplePath P).vertex P.steps = P.vertex 0 := by
  simp [reverseSimplePath]

theorem reverse_simple_twice (P : FiniteSimplePath) (i : Nat) (hi : i ≤ P.steps) :
    (reverseSimplePath (reverseSimplePath P)).vertex i = P.vertex i := by
  change P.vertex (P.steps-(P.steps-i)) = P.vertex i
  congr 1
  omega

def joinedVertex (P Q : FiniteSimplePath) (i : Nat) : Point :=
  if i ≤ P.steps then P.vertex i else Q.vertex (i-P.steps)

theorem joined_vertex_left (P Q : FiniteSimplePath) (i : Nat) (hi : i ≤ P.steps) :
    joinedVertex P Q i = P.vertex i := by
  simp [joinedVertex,hi]

theorem joined_vertex_right (P Q : FiniteSimplePath)
    (hj : P.vertex P.steps = Q.vertex 0) (j : Nat) :
    joinedVertex P Q (P.steps+j) = Q.vertex j := by
  by_cases h : j=0
  · subst j
    simp [joinedVertex,hj]
  · have hn : ¬ P.steps+j ≤ P.steps := by omega
    simp only [joinedVertex,if_neg hn]
    congr 1
    omega

/-- 交点条件必须另证：两段路径只在第一段末点/第二段起点相交。 -/
theorem joined_vertex_injective (P Q : FiniteSimplePath)
    (hm : ∀ s t, s ≤ P.steps → t ≤ Q.steps →
      P.vertex s = Q.vertex t → s=P.steps ∧ t=0)
    (s t : Nat) (hs : s ≤ P.steps+Q.steps) (ht : t ≤ P.steps+Q.steps)
    (he : joinedVertex P Q s = joinedVertex P Q t) : s=t := by
  by_cases hsl : s ≤ P.steps <;> by_cases htl : t ≤ P.steps
  · simp only [joinedVertex,if_pos hsl,if_pos htl] at he
    exact P.injective s t hsl htl he
  · simp only [joinedVertex,if_pos hsl,if_neg htl] at he
    have hh := hm s (t-P.steps) hsl (by omega) he
    omega
  · simp only [joinedVertex,if_neg hsl,if_pos htl] at he
    have hh := hm t (s-P.steps) htl (by omega) he.symm
    omega
  · simp only [joinedVertex,if_neg hsl,if_neg htl] at he
    have hh := Q.injective (s-P.steps) (t-P.steps) (by omega) (by omega) he
    omega

theorem joined_vertex_successive (P Q : FiniteSimplePath)
    (hj : P.vertex P.steps = Q.vertex 0) (i : Nat) (hi : i < P.steps+Q.steps) :
    neighbor (joinedVertex P Q i) (joinedVertex P Q (i+1)) := by
  by_cases hl : i < P.steps
  · rw [joined_vertex_left P Q i (by omega),joined_vertex_left P Q (i+1) (by omega)]
    exact P.successive i hl
  · have he : i=P.steps+(i-P.steps) := by omega
    have hf : i+1=P.steps+(i-P.steps+1) := by omega
    rw [he,joined_vertex_right P Q hj]
    have hg : P.steps+(i-P.steps)+1=P.steps+(i-P.steps+1) := by omega
    rw [hg,joined_vertex_right P Q hj]
    exact Q.successive (i-P.steps) (by omega)

def joinSimplePaths (P Q : FiniteSimplePath)
    (hj : P.vertex P.steps = Q.vertex 0)
    (hm : ∀ s t, s ≤ P.steps → t ≤ Q.steps →
      P.vertex s = Q.vertex t → s=P.steps ∧ t=0) : FiniteSimplePath where
  steps := P.steps+Q.steps
  vertex := joinedVertex P Q
  injective := joined_vertex_injective P Q hm
  successive := joined_vertex_successive P Q hj

theorem join_simple_steps (P Q : FiniteSimplePath) (hj hm) :
    (joinSimplePaths P Q hj hm).steps=P.steps+Q.steps := rfl

theorem join_simple_start (P Q : FiniteSimplePath) (hj hm) :
    (joinSimplePaths P Q hj hm).vertex 0=P.vertex 0 := by
  exact joined_vertex_left P Q 0 (Nat.zero_le _)

theorem join_simple_finish (P Q : FiniteSimplePath) (hj hm) :
    (joinSimplePaths P Q hj hm).vertex (P.steps+Q.steps)=Q.vertex Q.steps := by
  exact joined_vertex_right P Q hj Q.steps

theorem join_simple_vertex_count (P Q : FiniteSimplePath) (hj hm) :
    (joinSimplePaths P Q hj hm).steps+1+1=(P.steps+1)+(Q.steps+1) := by
  change P.steps+Q.steps+1+1=(P.steps+1)+(Q.steps+1)
  omega

def simplePathVertices (P : FiniteSimplePath) : List Point :=
  (List.range (P.steps+1)).map P.vertex

theorem simple_path_vertices_length (P : FiniteSimplePath) :
    (simplePathVertices P).length=P.steps+1 := by
  simp [simplePathVertices]

theorem simple_path_vertices_nodup (P : FiniteSimplePath) :
    (simplePathVertices P).Nodup := by
  apply nodup_map_on_members
  · exact List.nodup_range
  · intro s hs t ht he
    have hs' := List.mem_range.mp hs
    have ht' := List.mem_range.mp ht
    exact P.injective s t (by omega) (by omega) he

theorem joined_vertices_count (P Q : FiniteSimplePath) (hj hm) :
    (simplePathVertices (joinSimplePaths P Q hj hm)).length+1 =
      (simplePathVertices P).length+(simplePathVertices Q).length := by
  simp only [simple_path_vertices_length]
  exact join_simple_vertex_count P Q hj hm

/-- 路径的无向连续边；不声称路径没有额外的几何邻接。 -/
def SimplePathEdge (P : FiniteSimplePath) (p q : Point) : Prop :=
  ∃ i, i<P.steps ∧ ((p=P.vertex i ∧ q=P.vertex (i+1)) ∨
    (q=P.vertex i ∧ p=P.vertex (i+1)))

theorem simple_path_edge_neighbor (P : FiniteSimplePath) (p q : Point)
    (h : SimplePathEdge P p q) : neighbor p q := by
  obtain ⟨i,hi,h⟩ := h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact P.successive i hi
  · exact neighbor_symmetry _ _ (P.successive i hi)

theorem simple_path_edge_reverse_forward (P : FiniteSimplePath) (p q : Point)
    (h : SimplePathEdge P p q) : SimplePathEdge (reverseSimplePath P) p q := by
  obtain ⟨i,hi,h⟩ := h
  refine ⟨P.steps-(i+1),by change P.steps-(i+1)<P.steps; omega,?_⟩
  have h0 : P.steps-(P.steps-(i+1))=i+1 := by omega
  have h1 : P.steps-(P.steps-(i+1)+1)=i := by omega
  change (p=P.vertex (P.steps-(P.steps-(i+1))) ∧
    q=P.vertex (P.steps-(P.steps-(i+1)+1))) ∨
    (q=P.vertex (P.steps-(P.steps-(i+1))) ∧
    p=P.vertex (P.steps-(P.steps-(i+1)+1)))
  rw [h0,h1]
  rcases h with ⟨hp,hq⟩ | ⟨hq,hp⟩
  · exact Or.inr ⟨hq,hp⟩
  · exact Or.inl ⟨hp,hq⟩

theorem simple_path_edge_reverse_iff (P : FiniteSimplePath) (p q : Point) :
    SimplePathEdge (reverseSimplePath P) p q ↔ SimplePathEdge P p q := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := simple_path_edge_reverse_forward (reverseSimplePath P) p q h
    have hi' : i<P.steps := hi
    rw [reverse_simple_twice P i (by omega),reverse_simple_twice P (i+1) (by omega)] at h
    exact ⟨i,hi',h⟩
  · exact simple_path_edge_reverse_forward P p q

theorem simple_path_edge_join_left (P Q : FiniteSimplePath) (hj hm) (p q : Point)
    (h : SimplePathEdge P p q) : SimplePathEdge (joinSimplePaths P Q hj hm) p q := by
  obtain ⟨i,hi,h⟩ := h
  refine ⟨i,by change i<P.steps+Q.steps; omega,?_⟩
  change (p=joinedVertex P Q i ∧ q=joinedVertex P Q (i+1)) ∨
    (q=joinedVertex P Q i ∧ p=joinedVertex P Q (i+1))
  rw [joined_vertex_left P Q i (by omega),joined_vertex_left P Q (i+1) (by omega)]
  exact h

theorem simple_path_edge_join_right (P Q : FiniteSimplePath) (hj hm) (p q : Point)
    (h : SimplePathEdge Q p q) : SimplePathEdge (joinSimplePaths P Q hj hm) p q := by
  obtain ⟨i,hi,h⟩ := h
  refine ⟨P.steps+i,by change P.steps+i<P.steps+Q.steps; omega,?_⟩
  change (p=joinedVertex P Q (P.steps+i) ∧ q=joinedVertex P Q (P.steps+i+1)) ∨
    (q=joinedVertex P Q (P.steps+i) ∧ p=joinedVertex P Q (P.steps+i+1))
  have he : P.steps+i+1=P.steps+(i+1) := by omega
  rw [he,joined_vertex_right P Q hj i,joined_vertex_right P Q hj (i+1)]
  exact h

theorem simple_path_edge_join_iff (P Q : FiniteSimplePath) (hj hm) (p q : Point) :
    SimplePathEdge (joinSimplePaths P Q hj hm) p q ↔
      SimplePathEdge P p q ∨ SimplePathEdge Q p q := by
  constructor
  · rintro ⟨i,hi,h⟩
    change i<P.steps+Q.steps at hi
    change (p=joinedVertex P Q i ∧ q=joinedVertex P Q (i+1)) ∨
      (q=joinedVertex P Q i ∧ p=joinedVertex P Q (i+1)) at h
    by_cases hl : i<P.steps
    · rw [joined_vertex_left P Q i (by omega),joined_vertex_left P Q (i+1) (by omega)] at h
      exact Or.inl ⟨i,hl,h⟩
    · have h0 : i=P.steps+(i-P.steps) := by omega
      have h1 : i+1=P.steps+(i-P.steps+1) := by omega
      have he0 : joinedVertex P Q i=Q.vertex (i-P.steps) := by
        calc
          joinedVertex P Q i = joinedVertex P Q (P.steps+(i-P.steps)) := congrArg _ h0
          _ = Q.vertex (i-P.steps) := joined_vertex_right P Q hj _
      have he1 : joinedVertex P Q (i+1)=Q.vertex (i-P.steps+1) := by
        calc
          joinedVertex P Q (i+1) = joinedVertex P Q (P.steps+(i-P.steps+1)) := congrArg _ h1
          _ = Q.vertex (i-P.steps+1) := joined_vertex_right P Q hj _
      rw [he0,he1] at h
      exact Or.inr ⟨i-P.steps,by omega,h⟩
  · intro h
    rcases h with h | h
    · exact simple_path_edge_join_left P Q hj hm p q h
    · exact simple_path_edge_join_right P Q hj hm p q h

/-- 单宿主边到原边整条路径的归属一旦建立，即可导出正向覆盖所需的边穷尽。 -/
theorem generated_edges_transfer_to_whole_paths {α : Type}
    (V : List Point) (H : List HoneyHost) (choose : Point → Nat → Bool)
    (E : List α) (P : α → FiniteSimplePath)
    (howner : ∀ e, e∈routeHostList H choose → ∃ a, a∈E ∧
      ∀ p q, SimplePathEdge (hostSimplePath e) p q → SimplePathEdge (P a) p q)
    (p q : Point) (hp : fullGeneratedRegion V H choose p.1 p.2)
    (hq : fullGeneratedRegion V H choose q.1 q.2) (hn : neighbor p q) :
    ∃ a, a∈E ∧ SimplePathEdge (P a) p q := by
  obtain ⟨e,he,s,t,hs,ht,hps,hqt,hstep⟩ :=
    (full_generated_edge_iff_parameter_steps V H choose p q).mp ⟨hp,hq,hn⟩
  obtain ⟨a,ha,hm⟩ := howner e he
  refine ⟨a,ha,hm p q ?_⟩
  rcases hstep with h | h
  · refine ⟨s,by change s<routeSteps e.detour; omega,Or.inl ?_⟩
    change p=routeVertex e s ∧ q=routeVertex e (s+1)
    refine ⟨hps,?_⟩
    rw [h]
    exact hqt
  · refine ⟨t,by change t<routeSteps e.detour; omega,Or.inr ?_⟩
    change q=routeVertex e t ∧ p=routeVertex e (t+1)
    refine ⟨hqt,?_⟩
    rw [h]
    exact hps

/-- 可追溯的拼接证据。交点条件由调用者提供，尚非任意源图的自动布线。 -/
inductive HostPathAssembly : FiniteSimplePath → List RoutedHost → Prop where
  | host (e : RoutedHost) : HostPathAssembly (hostSimplePath e) [e]
  | reverse (P : FiniteSimplePath) (L : List RoutedHost)
      (h : HostPathAssembly P L) : HostPathAssembly (reverseSimplePath P) L
  | join (P Q : FiniteSimplePath) (L M : List RoutedHost)
      (hj : P.vertex P.steps=Q.vertex 0)
      (hm : ∀ s t, s≤P.steps → t≤Q.steps → P.vertex s=Q.vertex t → s=P.steps ∧ t=0)
      (hP : HostPathAssembly P L) (hQ : HostPathAssembly Q M) :
      HostPathAssembly (joinSimplePaths P Q hj hm) (L++M)

theorem assembled_host_edge_transport (P : FiniteSimplePath) (L : List RoutedHost)
    (ha : HostPathAssembly P L) :
    ∀ e, e∈L → ∀ p q, SimplePathEdge (hostSimplePath e) p q → SimplePathEdge P p q := by
  induction ha with
  | host e =>
      intro f hf p q h
      have he : f=e := List.mem_singleton.mp hf
      subst f
      exact h
  | reverse P L ha ih =>
      intro e he p q h
      exact simple_path_edge_reverse_forward P p q (ih e he p q h)
  | join P Q L M hj hm hP hQ ihP ihQ =>
      intro e he p q h
      rcases List.mem_append.mp he with he | he
      · exact simple_path_edge_join_left P Q hj hm p q (ihP e he p q h)
      · exact simple_path_edge_join_right P Q hj hm p q (ihQ e he p q h)

theorem assembled_generated_edge_exhaustive {α : Type}
    (V : List Point) (H : List HoneyHost) (choose : Point → Nat → Bool)
    (E : List α) (P : α → FiniteSimplePath) (L : α → List RoutedHost)
    (ha : ∀ a, a∈E → HostPathAssembly (P a) (L a))
    (howner : ∀ e, e∈routeHostList H choose → ∃ a, a∈E ∧ e∈L a)
    (p q : Point) (hp : fullGeneratedRegion V H choose p.1 p.2)
    (hq : fullGeneratedRegion V H choose q.1 q.2) (hn : neighbor p q) :
    ∃ a, a∈E ∧ SimplePathEdge (P a) p q := by
  apply generated_edges_transfer_to_whole_paths V H choose E P ?_ p q hp hq hn
  intro e he
  obtain ⟨a,ha',he'⟩ := howner e he
  exact ⟨a,ha',assembled_host_edge_transport (P a) (L a) (ha a ha') e he'⟩

/-- 拼接记录中的每个有效参数点都来自某个叶子宿主。 -/
theorem assembled_vertex_on_host (P : FiniteSimplePath) (L : List RoutedHost)
    (ha : HostPathAssembly P L) :
    ∀ i, i≤P.steps → ∃ e, e∈L ∧ hostRoute e (P.vertex i) := by
  induction ha with
  | host e =>
      intro i hi
      exact ⟨e,by simp,(host_route_iff_vertex e _).mpr ⟨i,hi,rfl⟩⟩
  | reverse P L ha ih =>
      intro i hi
      exact ih (P.steps-i) (by omega)
  | join P Q L M hj hm hP hQ ihP ihQ =>
      intro i hi
      change i≤P.steps+Q.steps at hi
      by_cases hl : i≤P.steps
      · obtain ⟨e,he,hp⟩ := ihP i hl
        refine ⟨e,List.mem_append_left _ he,?_⟩
        change hostRoute e (joinedVertex P Q i)
        rw [joined_vertex_left P Q i hl]
        exact hp
      · obtain ⟨e,he,hp⟩ := ihQ (i-P.steps) (by omega)
        refine ⟨e,List.mem_append_right _ he,?_⟩
        change hostRoute e (joinedVertex P Q i)
        simp only [joinedVertex,if_neg hl]
        exact hp

/-- 不同叶子宿主间的几何交点，必来自两边共有的组合端点。 -/
theorem assembled_intersection_endpoint (P Q : FiniteSimplePath) (L M : List RoutedHost)
    (hP : HostPathAssembly P L) (hQ : HostPathAssembly Q M)
    (hd : ∀ e, e∈L → ∀ f, f∈M → hostKey e.host≠hostKey f.host)
    (s t : Nat) (hs : s≤P.steps) (ht : t≤Q.steps)
    (he : P.vertex s=Q.vertex t) :
    ∃ e, e∈L ∧ ∃ f, f∈M ∧ ∃ v,
      hostIncident e.host v ∧ hostIncident f.host v ∧ P.vertex s=scaledAnchor v := by
  obtain ⟨e,heL,hpe⟩ := assembled_vertex_on_host P L hP s hs
  obtain ⟨f,hfM,hqf⟩ := assembled_vertex_on_host Q M hQ t ht
  rw [← he] at hqf
  obtain ⟨v,hv,hv',hp⟩ := distinct_routes_intersection e f _ (hd e heL f hfM) hpe hqf
  exact ⟨e,heL,f,hfM,v,hv,hv',hp⟩

/-- 从宿主端点组合分离推导 joinSimplePaths 所需的参数交点条件。 -/
theorem assembled_join_intersection (P Q : FiniteSimplePath) (L M : List RoutedHost)
    (hP : HostPathAssembly P L) (hQ : HostPathAssembly Q M) (v : Point)
    (hfinish : P.vertex P.steps=scaledAnchor v) (hstart : Q.vertex 0=scaledAnchor v)
    (hd : ∀ e, e∈L → ∀ f, f∈M → hostKey e.host≠hostKey f.host)
    (hc : ∀ e, e∈L → ∀ f, f∈M → ∀ w,
      hostIncident e.host w → hostIncident f.host w → w=v) :
    ∀ s t, s≤P.steps → t≤Q.steps → P.vertex s=Q.vertex t → s=P.steps ∧ t=0 := by
  intro s t hs ht he
  obtain ⟨e,heL,f,hfM,w,hw,hw',hp⟩ :=
    assembled_intersection_endpoint P Q L M hP hQ hd s t hs ht he
  have hv := hc e heL f hfM w hw hw'
  subst w
  constructor
  · exact P.injective s P.steps hs (Nat.le_refl _) (hp.trans hfinish.symm)
  · exact Q.injective t 0 ht (Nat.zero_le _) (he.symm.trans (hp.trans hstart.symm))

theorem assemble_join_from_host_endpoints (P Q : FiniteSimplePath) (L M : List RoutedHost)
    (hP : HostPathAssembly P L) (hQ : HostPathAssembly Q M) (v : Point)
    (hfinish : P.vertex P.steps=scaledAnchor v) (hstart : Q.vertex 0=scaledAnchor v)
    (hd : ∀ e, e∈L → ∀ f, f∈M → hostKey e.host≠hostKey f.host)
    (hc : ∀ e, e∈L → ∀ f, f∈M → ∀ w,
      hostIncident e.host w → hostIncident f.host w → w=v) :
    ∃ R : FiniteSimplePath, HostPathAssembly R (L++M) ∧
      R.steps=P.steps+Q.steps ∧ R.vertex 0=P.vertex 0 ∧
      R.vertex R.steps=Q.vertex Q.steps := by
  have hj := hfinish.trans hstart.symm
  have hm := assembled_join_intersection P Q L M hP hQ v hfinish hstart hd hc
  refine ⟨joinSimplePaths P Q hj hm,HostPathAssembly.join P Q L M hj hm hP hQ,
    rfl,join_simple_start P Q hj hm,?_⟩
  exact join_simple_finish P Q hj hm

theorem assembled_paths_disjoint (P Q : FiniteSimplePath) (L M : List RoutedHost)
    (hP : HostPathAssembly P L) (hQ : HostPathAssembly Q M)
    (hd : ∀ e, e∈L → ∀ f, f∈M → hostKey e.host≠hostKey f.host)
    (hc : ∀ e, e∈L → ∀ f, f∈M → ∀ w,
      hostIncident e.host w → ¬ hostIncident f.host w)
    (s t : Nat) (hs : s≤P.steps) (ht : t≤Q.steps) : P.vertex s≠Q.vertex t := by
  intro he
  obtain ⟨e,heL,f,hfM,w,hw,hw',_⟩ :=
    assembled_intersection_endpoint P Q L M hP hQ hd s t hs ht he
  exact hc e heL f hfM w hw hw'

/-- 允许共享整条路径的端点，但第一条路径的内部点不能落在第二条路径上。 -/
theorem assembled_internal_point_separated (P Q : FiniteSimplePath) (L M : List RoutedHost)
    (hP : HostPathAssembly P L) (hQ : HostPathAssembly Q M)
    (hd : ∀ e, e∈L → ∀ f, f∈M → hostKey e.host≠hostKey f.host)
    (hc : ∀ e, e∈L → ∀ f, f∈M → ∀ w,
      hostIncident e.host w → hostIncident f.host w →
        scaledAnchor w=P.vertex 0 ∨ scaledAnchor w=P.vertex P.steps)
    (s t : Nat) (hs0 : 0<s) (hs : s<P.steps) (ht : t≤Q.steps) :
    P.vertex s≠Q.vertex t := by
  intro he
  obtain ⟨e,heL,f,hfM,w,hw,hw',hp⟩ :=
    assembled_intersection_endpoint P Q L M hP hQ hd s t (Nat.le_of_lt hs) ht he
  rcases hc e heL f hfM w hw hw' with h | h
  · have hi := P.injective s 0 (Nat.le_of_lt hs) (Nat.zero_le _) (hp.trans h)
    omega
  · have hi := P.injective s P.steps (Nat.le_of_lt hs) (Nat.le_refl _) (hp.trans h)
    omega

structure DirectedHost where
  route : RoutedHost
  reversed : Bool

def DirectedHost.first (d : DirectedHost) : Point :=
  if d.reversed then d.route.host.finish else d.route.host.start
def DirectedHost.last (d : DirectedHost) : Point :=
  if d.reversed then d.route.host.start else d.route.host.finish
def DirectedHost.path (d : DirectedHost) : FiniteSimplePath :=
  if d.reversed then reverseSimplePath (hostSimplePath d.route) else hostSimplePath d.route

theorem directed_host_incident (d : DirectedHost) (w : Point) :
    hostIncident d.route.host w ↔ w=d.first ∨ w=d.last := by
  cases d with
  | mk e b => cases b <;> simp [hostIncident,DirectedHost.first,DirectedHost.last,or_comm]

theorem directed_host_distinct (d : DirectedHost) : d.first≠d.last := by
  have h := host_start_ne_finish d.route.host
  cases d with
  | mk e b => cases b <;> simp_all [DirectedHost.first,DirectedHost.last,ne_comm]

theorem directed_host_path_start (d : DirectedHost) : d.path.vertex 0=scaledAnchor d.first := by
  cases d with
  | mk e b =>
      cases b
      · exact route_vertex_start e
      · exact (reverse_simple_start (hostSimplePath e)).trans (route_vertex_finish e)

theorem directed_host_path_finish (d : DirectedHost) :
    d.path.vertex d.path.steps=scaledAnchor d.last := by
  cases d with
  | mk e b =>
      cases b
      · exact route_vertex_finish e
      · exact (reverse_simple_finish (hostSimplePath e)).trans (route_vertex_start e)

theorem directed_host_assembly (d : DirectedHost) : HostPathAssembly d.path [d.route] := by
  cases d with
  | mk e b =>
      cases b
      · exact HostPathAssembly.host e
      · exact HostPathAssembly.reverse _ _ (HostPathAssembly.host e)

theorem directed_host_steps (d : DirectedHost) : d.path.steps=routeSteps d.route.detour := by
  cases d with
  | mk e b => cases b <;> rfl

theorem same_host_key_incident (e f : HoneyHost) (hk : hostKey e=hostKey f) (w : Point) :
    hostIncident e w ↔ hostIncident f w := by
  have hs : e.start=f.start := congrArg Prod.fst hk
  have hd : e.direction.val=f.direction.val := congrArg Prod.snd hk
  simp only [hostIncident,HoneyHost.finish,hs,hd]

/-- 非空简单宿主链；新增末点必须未出现，输入条件仅涉及组合顶点。 -/
inductive SimpleHostChain : Point → Point → List Point → List RoutedHost → Prop where
  | single (d : DirectedHost) : SimpleHostChain d.first d.last [d.first,d.last] [d.route]
  | snoc {a b : Point} {W : List Point} {L : List RoutedHost}
      (h : SimpleHostChain a b W L) (d : DirectedHost)
      (hj : d.first=b) (hf : d.last∉W) :
      SimpleHostChain a d.last (W++[d.last]) (L++[d.route])

theorem simple_host_chain_vertices_nodup {a b W L} (h : SimpleHostChain a b W L) : W.Nodup := by
  induction h with
  | single d => simp [directed_host_distinct d]
  | snoc h d hj hf ih =>
      apply nodup_append_of_nodup ih (by simp)
      intro w hw he
      have he' : w=d.last := List.mem_singleton.mp he
      subst w
      exact hf hw

theorem simple_host_chain_last_mem {a b W L} (h : SimpleHostChain a b W L) : b∈W := by
  cases h with
  | single d => simp
  | snoc h d hj hf => simp

theorem simple_host_chain_incident_mem {a b W L} (h : SimpleHostChain a b W L) :
    ∀ e, e∈L → ∀ w, hostIncident e.host w → w∈W := by
  induction h with
  | single d =>
      intro e he w hw
      have he' : e=d.route := List.mem_singleton.mp he
      subst e
      rcases (directed_host_incident d w).mp hw with hw | hw
      · simp [hw]
      · simp [hw]
  | @snoc a b W L h d hj hf ih =>
      intro e he w hw
      rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ (ih e he w hw)
      · have he' : e=d.route := List.mem_singleton.mp he
        subst e
        rcases (directed_host_incident d w).mp hw with hw | hw
        · have hb : b∈W := simple_host_chain_last_mem h
          rw [hw,hj]
          exact List.mem_append_left _ hb
        · exact List.mem_append_right _ (List.mem_singleton.mpr hw)

theorem simple_host_chain_extend_separation {a b W L} (h : SimpleHostChain a b W L)
    (d : DirectedHost) (hj : d.first=b) (hf : d.last∉W) :
    (∀ e, e∈L → hostKey e.host≠hostKey d.route.host) ∧
    (∀ e, e∈L → ∀ w, hostIncident e.host w → hostIncident d.route.host w → w=b) := by
  constructor
  · intro e he hk
    have hd : hostIncident d.route.host d.last := (directed_host_incident d d.last).mpr (Or.inr rfl)
    have he' := (same_host_key_incident e.host d.route.host hk d.last).mpr hd
    exact hf (simple_host_chain_incident_mem h e he d.last he')
  · intro e he w hw hd
    rcases (directed_host_incident d w).mp hd with hw' | hw'
    · exact hw'.trans hj
    · have hm := simple_host_chain_incident_mem h e he w hw
      rw [hw'] at hm
      exact False.elim (hf hm)

theorem simple_host_chain_realization {a b W L} (h : SimpleHostChain a b W L) :
    ∃ P : FiniteSimplePath, HostPathAssembly P L ∧ P.vertex 0=scaledAnchor a ∧
      P.vertex P.steps=scaledAnchor b ∧ P.steps=(L.map (fun e => routeSteps e.detour)).sum := by
  induction h with
  | single d =>
      refine ⟨d.path,directed_host_assembly d,directed_host_path_start d,directed_host_path_finish d,?_⟩
      simpa using directed_host_steps d
  | @snoc a b W L h d hj hf ih =>
      obtain ⟨P,hP,hstart,hfinish,hlen⟩ := ih
      obtain ⟨hd,hc⟩ := simple_host_chain_extend_separation h d hj hf
      have hds : d.path.vertex 0=scaledAnchor b := (directed_host_path_start d).trans (congrArg scaledAnchor hj)
      obtain ⟨R,hR,hrlen,hrs,hrt⟩ := assemble_join_from_host_endpoints
        P d.path L [d.route] hP (directed_host_assembly d) b hfinish hds
        (by
          intro e he f hf'
          have heq : f=d.route := List.mem_singleton.mp hf'
          subst f
          exact hd e he)
        (by
          intro e he f hf' w hw hw'
          have heq : f=d.route := List.mem_singleton.mp hf'
          subst f
          exact hc e he w hw hw')
      refine ⟨R,hR,hrs.trans hstart,hrt.trans (directed_host_path_finish d),?_⟩
      rw [hrlen,hlen,directed_host_steps]
      have hsum : ∀ xs : List Nat,
          (xs++[routeSteps d.route.detour]).sum=xs.sum+routeSteps d.route.detour := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih => simp [List.sum_cons,ih,Nat.add_assoc]
      simp only [List.map_append,List.map_cons,List.map_nil]
      exact (hsum _).symm

/-- 组合链的共同顶点条件传递为几何内部点分离。 -/
theorem chain_family_internal_separation {a b c d W V L M}
    (hL : SimpleHostChain a b W L) (hM : SimpleHostChain c d V M)
    (P Q : FiniteSimplePath) (hP : HostPathAssembly P L) (hQ : HostPathAssembly Q M)
    (hs : P.vertex 0=scaledAnchor a) (ht : P.vertex P.steps=scaledAnchor b)
    (hd : ∀ e, e∈L → ∀ f, f∈M → hostKey e.host≠hostKey f.host)
    (hc : ∀ w, w∈W → w∈V → w=a ∨ w=b)
    (i j : Nat) (hi0 : 0<i) (hi : i<P.steps) (hj : j≤Q.steps) :
    P.vertex i≠Q.vertex j := by
  apply assembled_internal_point_separated P Q L M hP hQ hd ?_ i j hi0 hi hj
  intro e he f hf w hw hw'
  have hW := simple_host_chain_incident_mem hL e he w hw
  have hV := simple_host_chain_incident_mem hM f hf w hw'
  rcases hc w hW hV with h | h
  · subst w
    exact Or.inl hs.symm
  · subst w
    exact Or.inr ht.symm

/-- 两条组合链的顶点完全分离时无需另外输入宿主 key 分离。 -/
theorem disjoint_chain_keys {a b c d W V L M}
    (hL : SimpleHostChain a b W L) (hM : SimpleHostChain c d V M)
    (hc : ∀ w, w∈W → w∉V) :
    ∀ e, e∈L → ∀ f, f∈M → hostKey e.host≠hostKey f.host := by
  intro e he f hf hk
  have hw : hostIncident e.host e.host.start := Or.inl rfl
  have hv := (same_host_key_incident e.host f.host hk e.host.start).mp hw
  exact hc e.host.start (simple_host_chain_incident_mem hL e he _ hw)
    (simple_host_chain_incident_mem hM f hf _ hv)

theorem disjoint_chains_realize_disjoint {a b c d W V L M}
    (hL : SimpleHostChain a b W L) (hM : SimpleHostChain c d V M)
    (P Q : FiniteSimplePath) (hP : HostPathAssembly P L) (hQ : HostPathAssembly Q M)
    (hc : ∀ w, w∈W → w∉V)
    (i j : Nat) (hi : i≤P.steps) (hj : j≤Q.steps) : P.vertex i≠Q.vertex j := by
  apply assembled_paths_disjoint P Q L M hP hQ (disjoint_chain_keys hL hM hc) ?_ i j hi hj
  intro e he f hf w hw hw'
  exact hc w (simple_host_chain_incident_mem hL e he w hw)
    (simple_host_chain_incident_mem hM f hf w hw')

def hostSlot (z : Point × Bool) : Point := if z.2 then bOf z.1 else aOf z.1

theorem host_slot_injective (x y : Point × Bool) (h : hostSlot x=hostSlot y) : x=y := by
  obtain ⟨p,b⟩ := x
  obtain ⟨q,c⟩ := y
  cases b <;> cases c
  · have hh := congrArg recoverA h
    simp only [hostSlot,Bool.false_eq_true,ite_false,recoverA_aOf] at hh
    exact congrArg (fun z : Point => (z,false)) hh
  · have hh := congrArg color h
    simp only [hostSlot,Bool.false_eq_true,ite_false,ite_true,aOf_color,bOf_color] at hh
    omega
  · have hh := congrArg color h
    simp only [hostSlot,Bool.false_eq_true,ite_false,ite_true,aOf_color,bOf_color] at hh
    omega
  · have hh := congrArg recoverB h
    simp only [hostSlot,ite_true,recoverB_bOf] at hh
    exact congrArg (fun z : Point => (z,true)) hh

theorem distinct_grid_points_slots_disjoint (p q : Point) (b c : Bool) (h : p≠q) :
    hostSlot (p,b)≠hostSlot (q,c) := by
  intro he
  exact h (congrArg Prod.fst (host_slot_injective _ _ he))

theorem tagged_path_replacement_nodup (L : List (Point × Bool)) (h : L.Nodup) :
    (L.map hostSlot).Nodup := by
  apply nodup_map_of_injective
  · exact host_slot_injective
  · exact h

def expandedTags (L : List Point) (sides : Point → List Bool) : List (Point × Bool) :=
  L.flatMap (fun p => (sides p).map (fun b => (p,b)))

theorem expanded_tags_nodup (L : List Point) (sides : Point → List Bool)
    (hL : L.Nodup) (hs : ∀ p, p∈L → (sides p).Nodup) :
    (expandedTags L sides).Nodup := by
  apply disjoint_family_flatMap_nodup
  · intro p hp
    apply nodup_map_of_injective
    · intro b c he
      exact congrArg Prod.snd he
    · exact hs p hp
  · apply hL.imp
    intro p q hpq z hz hz'
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hz
    obtain ⟨c,hc,he'⟩ := List.mem_map.mp hz'
    exact hpq (congrArg Prod.fst (he.trans he'.symm))

theorem expanded_host_path_nodup (L : List Point) (sides : Point → List Bool)
    (hL : L.Nodup) (hs : ∀ p, p∈L → (sides p).Nodup) :
    ((expandedTags L sides).map hostSlot).Nodup :=
  tagged_path_replacement_nodup _ (expanded_tags_nodup L sides hL hs)

/-- 入口与出口同侧时仅保留一个点，否则按行进顺序保留两个点。 -/
def visitSides (entry exit : Bool) : List Bool :=
  if entry=exit then [entry] else [entry,exit]

theorem visit_sides_nodup (entry exit : Bool) : (visitSides entry exit).Nodup := by
  cases entry <;> cases exit <;> simp [visitSides]

theorem port_expanded_path_nodup (L : List Point) (entry exit : Point → Bool)
    (hL : L.Nodup) :
    ((expandedTags L (fun p => visitSides (entry p) (exit p))).map hostSlot).Nodup := by
  apply expanded_host_path_nodup L _ hL
  intro p hp
  exact visit_sides_nodup _ _

theorem internal_host_end (p : Point) : hostEnd (aOf p) 0=bOf p := by
  apply Prod.ext <;> simp [hostEnd,hostStep,aOf,bOf,anchorA,anchorB] <;> omega

theorem east_host_end (p : Point) : hostEnd (bOf p) 2=aOf (p.1+1,p.2) := by
  apply Prod.ext <;> simp [hostEnd,hostStep,aOf,bOf,anchorA,anchorB] <;> omega

theorem north_host_end (p : Point) : hostEnd (bOf p) 1=aOf (p.1,p.2+1) := by
  apply Prod.ext <;> simp [hostEnd,hostStep,aOf,bOf,anchorA,anchorB] <;> omega

def internalGridHost (p : Point) : HoneyHost where
  start := aOf p
  direction := ⟨0,by decide⟩
  start_mem := aOf_mem_W p
  end_mem := by rw [internal_host_end]; exact bOf_mem_W p

def eastGridHost (p : Point) : HoneyHost where
  start := bOf p
  direction := ⟨2,by decide⟩
  start_mem := bOf_mem_W p
  end_mem := by rw [east_host_end]; exact aOf_mem_W _

def northGridHost (p : Point) : HoneyHost where
  start := bOf p
  direction := ⟨1,by decide⟩
  start_mem := bOf_mem_W p
  end_mem := by rw [north_host_end]; exact aOf_mem_W _

theorem internal_grid_host_finish (p : Point) : (internalGridHost p).finish=bOf p :=
  internal_host_end p
theorem east_grid_host_finish (p : Point) : (eastGridHost p).finish=aOf (p.1+1,p.2) :=
  east_host_end p
theorem north_grid_host_finish (p : Point) : (northGridHost p).finish=aOf (p.1,p.2+1) :=
  north_host_end p

inductive GridDirection where
  | east | west | north | south

def gridNext (p : Point) : GridDirection → Point
  | .east => (p.1+1,p.2)
  | .west => (p.1-1,p.2)
  | .north => (p.1,p.2+1)
  | .south => (p.1,p.2-1)

def gridExitSide : GridDirection → Bool
  | .east | .north => true
  | .west | .south => false

def gridDirectedHost (p : Point) (detour : Bool) : GridDirection → DirectedHost
  | .east => ⟨⟨eastGridHost p,detour⟩,false⟩
  | .west => ⟨⟨eastGridHost (p.1-1,p.2),detour⟩,true⟩
  | .north => ⟨⟨northGridHost p,detour⟩,false⟩
  | .south => ⟨⟨northGridHost (p.1,p.2-1),detour⟩,true⟩

theorem grid_directed_first (p : Point) (b : Bool) (d : GridDirection) :
    (gridDirectedHost p b d).first=hostSlot (p,gridExitSide d) := by
  cases d <;> simp [gridDirectedHost,DirectedHost.first,gridExitSide,hostSlot,
    eastGridHost,northGridHost,HoneyHost.finish,east_host_end,north_host_end]

theorem grid_directed_last (p : Point) (b : Bool) (d : GridDirection) :
    (gridDirectedHost p b d).last=hostSlot (gridNext p d,!(gridExitSide d)) := by
  cases d <;> simp [gridDirectedHost,DirectedHost.last,gridExitSide,gridNext,hostSlot,
    eastGridHost,northGridHost,HoneyHost.finish,east_host_end,north_host_end]

theorem grid_directed_geometric_endpoints (p : Point) (b : Bool) (d : GridDirection) :
    (gridDirectedHost p b d).path.vertex 0=scaledAnchor (hostSlot (p,gridExitSide d)) ∧
    (gridDirectedHost p b d).path.vertex (gridDirectedHost p b d).path.steps=
      scaledAnchor (hostSlot (gridNext p d,!(gridExitSide d))) := by
  constructor
  · rw [directed_host_path_start,grid_directed_first]
  · rw [directed_host_path_finish,grid_directed_last]

inductive HostWalk : Point → List DirectedHost → Point → Prop where
  | nil (p : Point) : HostWalk p [] p
  | cons (d : DirectedHost) {L : List DirectedHost} {q : Point}
      (h : HostWalk d.last L q) : HostWalk d.first (d::L) q

def internalConnector (p : Point) (entry exit : Bool) : List DirectedHost :=
  if entry=exit then [] else [⟨⟨internalGridHost p,false⟩,entry⟩]

theorem internal_connector_walk (p : Point) (entry exit : Bool) :
    HostWalk (hostSlot (p,entry)) (internalConnector p entry exit) (hostSlot (p,exit)) := by
  cases entry <;> cases exit
  · exact HostWalk.nil _
  · have h := HostWalk.cons (⟨⟨internalGridHost p,false⟩,false⟩ : DirectedHost)
      (HostWalk.nil (⟨⟨internalGridHost p,false⟩,false⟩ : DirectedHost).last)
    simpa [internalConnector,hostSlot,DirectedHost.first,DirectedHost.last,
      internalGridHost,HoneyHost.finish,internal_host_end] using h
  · have h := HostWalk.cons (⟨⟨internalGridHost p,false⟩,true⟩ : DirectedHost)
      (HostWalk.nil (⟨⟨internalGridHost p,false⟩,true⟩ : DirectedHost).last)
    simpa [internalConnector,hostSlot,DirectedHost.first,DirectedHost.last,
      internalGridHost,HoneyHost.finish,internal_host_end] using h
  · exact HostWalk.nil _

theorem host_walk_append {p q r : Point} {L M : List DirectedHost}
    (hL : HostWalk p L q) (hM : HostWalk q M r) : HostWalk p (L++M) r := by
  induction hL with
  | nil p => exact hM
  | cons d h ih => exact HostWalk.cons d (ih hM)

theorem grid_step_host_walk (p : Point) (b : Bool) (d : GridDirection) :
    HostWalk (hostSlot (p,gridExitSide d)) [gridDirectedHost p b d]
      (hostSlot (gridNext p d,!(gridExitSide d))) := by
  rw [← grid_directed_first p b d,← grid_directed_last p b d]
  exact HostWalk.cons _ (HostWalk.nil _)

def gridWalkEnd (p : Point) : List GridDirection → Point
  | [] => p
  | d::ds => gridWalkEnd (gridNext p d) ds

/-- 每步插入局部侧别连接；空后缀连接到指定终点代表侧。 -/
def generateHostWalk (p : Point) (entry finishSide : Bool)
    (choose : Point → GridDirection → Bool) : List GridDirection → List DirectedHost
  | [] => internalConnector p entry finishSide
  | d::ds => internalConnector p entry (gridExitSide d) ++
      gridDirectedHost p (choose p d) d ::
        generateHostWalk (gridNext p d) (!(gridExitSide d)) finishSide choose ds

theorem generated_host_walk_correct (ds : List GridDirection) :
    ∀ p entry finishSide choose,
      HostWalk (hostSlot (p,entry)) (generateHostWalk p entry finishSide choose ds)
        (hostSlot (gridWalkEnd p ds,finishSide)) := by
  induction ds with
  | nil =>
      intro p entry finishSide choose
      exact internal_connector_walk p entry finishSide
  | cons d ds ih =>
      intro p entry finishSide choose
      have htail := ih (gridNext p d) (!(gridExitSide d)) finishSide choose
      have hstep := grid_step_host_walk p (choose p d) d
      have hrest := host_walk_append hstep htail
      have htotal := host_walk_append (internal_connector_walk p entry (gridExitSide d)) hrest
      simpa only [generateHostWalk,gridWalkEnd,List.singleton_append] using htotal

theorem generated_empty_walk (p : Point) (side : Bool) (choose) :
    generateHostWalk p side side choose []=[] := by
  simp [generateHostWalk,internalConnector]

def gridWalkVertices (p : Point) : List GridDirection → List Point
  | [] => [p]
  | d::ds => p::gridWalkVertices (gridNext p d) ds

def generatedWalkTags (p : Point) (entry finishSide : Bool) : List GridDirection → List (Point × Bool)
  | [] => (visitSides entry finishSide).map (fun b => (p,b))
  | d::ds => (visitSides entry (gridExitSide d)).map (fun b => (p,b)) ++
      generatedWalkTags (gridNext p d) (!(gridExitSide d)) finishSide ds

theorem generated_tag_origin (ds : List GridDirection) : ∀ p entry finishSide z,
    z∈generatedWalkTags p entry finishSide ds → z.1∈gridWalkVertices p ds := by
  induction ds with
  | nil =>
      intro p entry finishSide z hz
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
      simp [gridWalkVertices]
  | cons d ds ih =>
      intro p entry finishSide z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ _ _ hz)

theorem generated_tags_nodup (ds : List GridDirection) : ∀ p entry finishSide,
    (gridWalkVertices p ds).Nodup → (generatedWalkTags p entry finishSide ds).Nodup := by
  induction ds with
  | nil =>
      intro p entry finishSide hn
      apply nodup_map_of_injective
      · intro b c he
        exact congrArg Prod.snd he
      · exact visit_sides_nodup _ _
  | cons d ds ih =>
      intro p entry finishSide hn
      have hn' := List.nodup_cons.mp hn
      apply nodup_append_of_nodup
      · apply nodup_map_of_injective
        · intro b c he
          exact congrArg Prod.snd he
        · exact visit_sides_nodup _ _
      · exact ih _ _ _ hn'.2
      · intro z hz hz'
        obtain ⟨b,hb,he⟩ := List.mem_map.mp hz
        have hm := generated_tag_origin ds _ _ _ z hz'
        have hp : z.1=p := (congrArg Prod.fst he).symm
        rw [hp] at hm
        exact hn'.1 hm

theorem generated_host_vertices_nodup (p : Point) (entry finishSide : Bool)
    (ds : List GridDirection) (hn : (gridWalkVertices p ds).Nodup) :
    ((generatedWalkTags p entry finishSide ds).map hostSlot).Nodup :=
  tagged_path_replacement_nodup _ (generated_tags_nodup ds p entry finishSide hn)

theorem connector_vertex_identity (p : Point) (entry exit : Bool) (T : List Point) :
    (internalConnector p entry exit).map DirectedHost.first ++ hostSlot (p,exit)::T =
      ((visitSides entry exit).map (fun b => hostSlot (p,b))) ++ T := by
  cases entry <;> cases exit <;>
    simp [internalConnector,visitSides,DirectedHost.first,internalGridHost,
      HoneyHost.finish,internal_host_end,hostSlot]

theorem generated_walk_vertex_identity (ds : List GridDirection) : ∀ p entry finishSide choose,
    (generateHostWalk p entry finishSide choose ds).map DirectedHost.first ++
      [hostSlot (gridWalkEnd p ds,finishSide)] =
      (generatedWalkTags p entry finishSide ds).map hostSlot := by
  induction ds with
  | nil =>
      intro p entry finishSide choose
      simpa only [generateHostWalk,gridWalkEnd,generatedWalkTags,List.map_map,List.append_nil]
        using connector_vertex_identity p entry finishSide []
  | cons d ds ih =>
      intro p entry finishSide choose
      simp only [generateHostWalk,gridWalkEnd,generatedWalkTags,List.map_append,List.map_cons,
        List.append_assoc,List.cons_append,grid_directed_first]
      rw [ih]
      rw [connector_vertex_identity]
      simp only [List.map_map,Function.comp_def]

theorem generated_walk_actual_vertices_nodup (p : Point) (entry finishSide : Bool)
    (choose : Point → GridDirection → Bool) (ds : List GridDirection)
    (hn : (gridWalkVertices p ds).Nodup) :
    ((generateHostWalk p entry finishSide choose ds).map DirectedHost.first ++
      [hostSlot (gridWalkEnd p ds,finishSide)]).Nodup := by
  rw [generated_walk_vertex_identity]
  exact generated_host_vertices_nodup p entry finishSide ds hn

theorem host_walk_vertex_forms {p q D} (h : HostWalk p D q) :
    D.map DirectedHost.first ++ [q]=p::D.map DirectedHost.last := by
  induction h with
  | nil p => rfl
  | cons d h ih => simpa using congrArg (List.cons d.first) ih

theorem extend_simple_chain_by_walk {p q D} (hw : HostWalk p D q) :
    ∀ a W L, SimpleHostChain a p W L →
      (W++D.map DirectedHost.last).Nodup →
      SimpleHostChain a q (W++D.map DirectedHost.last) (L++D.map DirectedHost.route) := by
  induction hw with
  | nil p =>
      intro a W L hc hn
      simpa using hc
  | @cons d T q hw ih =>
      intro a W L hc hn
      have hf : d.last∉W := by
        intro hm
        have hp := (List.pairwise_append.mp hn).2.2
        exact hp d.last hm d.last (by simp) rfl
      have hc' := SimpleHostChain.snoc hc d rfl hf
      have hn' : ((W++[d.last])++T.map DirectedHost.last).Nodup := by
        simpa [List.append_assoc] using hn
      have hr := ih a (W++[d.last]) (L++[d.route]) hc' hn'
      simpa [List.append_assoc] using hr

theorem nonempty_host_walk_to_chain {p q D} (hw : HostWalk p D q)
    (hne : D≠[]) (hn : (D.map DirectedHost.first++[q]).Nodup) :
    SimpleHostChain p q (D.map DirectedHost.first++[q]) (D.map DirectedHost.route) := by
  have he := host_walk_vertex_forms hw
  rw [he] at hn ⊢
  cases hw with
  | nil p => exact False.elim (hne rfl)
  | cons d ht =>
      have hr := extend_simple_chain_by_walk ht d.first [d.first,d.last] [d.route]
        (SimpleHostChain.single d) (by simpa using hn)
      simpa using hr

theorem generated_host_walk_nonempty (p : Point) (entry finishSide : Bool) (choose)
    (d : GridDirection) (ds : List GridDirection) :
    generateHostWalk p entry finishSide choose (d::ds)≠[] := by
  simp [generateHostWalk]

theorem generated_simple_host_chain (p : Point) (entry finishSide : Bool) (choose)
    (d : GridDirection) (ds : List GridDirection)
    (hn : (gridWalkVertices p (d::ds)).Nodup) :
    SimpleHostChain (hostSlot (p,entry)) (hostSlot (gridWalkEnd p (d::ds),finishSide))
      ((generatedWalkTags p entry finishSide (d::ds)).map hostSlot)
      ((generateHostWalk p entry finishSide choose (d::ds)).map DirectedHost.route) := by
  have h := nonempty_host_walk_to_chain (generated_host_walk_correct (d::ds) p entry finishSide choose)
    (generated_host_walk_nonempty p entry finishSide choose d ds)
    (generated_walk_actual_vertices_nodup p entry finishSide choose (d::ds) hn)
  simpa only [generated_walk_vertex_identity] using h

theorem generated_geometric_simple_path (p : Point) (entry finishSide : Bool) (choose)
    (d : GridDirection) (ds : List GridDirection)
    (hn : (gridWalkVertices p (d::ds)).Nodup) :
    ∃ P : FiniteSimplePath,
      HostPathAssembly P ((generateHostWalk p entry finishSide choose (d::ds)).map DirectedHost.route) ∧
      P.vertex 0=scaledAnchor (hostSlot (p,entry)) ∧
      P.vertex P.steps=scaledAnchor (hostSlot (gridWalkEnd p (d::ds),finishSide)) ∧
      P.steps=(((generateHostWalk p entry finishSide choose (d::ds)).map DirectedHost.route).map
        (fun e => routeSteps e.detour)).sum := by
  exact simple_host_chain_realization (generated_simple_host_chain p entry finishSide choose d ds hn)

def detourCount (L : List RoutedHost) : Nat :=
  (L.map (fun e => if e.detour then 1 else 0)).sum

theorem route_total_steps (L : List RoutedHost) :
    (L.map (fun e => routeSteps e.detour)).sum=40*L.length+5*detourCount L := by
  induction L with
  | nil => simp [detourCount]
  | cons e L ih =>
      cases hb : e.detour <;>
        simp [detourCount,List.sum_cons,routeSteps,hb] at ih ⊢ <;> omega

theorem one_detour_odd_length (L : List RoutedHost) (h : detourCount L=1) :
    (L.map (fun e => routeSteps e.detour)).sum=2*(20*L.length+2)+1 := by
  rw [route_total_steps,h]
  omega

theorem simple_chain_one_detour_realization {a b W L}
    (hc : SimpleHostChain a b W L) (hd : detourCount L=1) :
    ∃ P : FiniteSimplePath, HostPathAssembly P L ∧
      P.vertex 0=scaledAnchor a ∧ P.vertex P.steps=scaledAnchor b ∧
      P.steps=2*(20*L.length+2)+1 := by
  obtain ⟨P,hP,hs,ht,hl⟩ := simple_host_chain_realization hc
  exact ⟨P,hP,hs,ht,hl.trans (one_detour_odd_length L hd)⟩

def setHostDetour (b : Bool) (d : DirectedHost) : DirectedHost :=
  ⟨⟨d.route.host,b⟩,d.reversed⟩

theorem set_host_detour_first (b : Bool) (d : DirectedHost) : (setHostDetour b d).first=d.first := rfl
theorem set_host_detour_last (b : Bool) (d : DirectedHost) : (setHostDetour b d).last=d.last := rfl

def oneDetourWalk : List DirectedHost → List DirectedHost
  | [] => []
  | d::ds => setHostDetour true d :: ds.map (setHostDetour false)

theorem straight_host_walk {p q D} (h : HostWalk p D q) :
    HostWalk p (D.map (setHostDetour false)) q := by
  induction h with
  | nil p => exact HostWalk.nil p
  | cons d h ih => exact HostWalk.cons (setHostDetour false d) ih

theorem one_detour_host_walk {p q D} (h : HostWalk p D q) :
    HostWalk p (oneDetourWalk D) q := by
  cases h with
  | nil p => exact HostWalk.nil p
  | cons d h => exact HostWalk.cons (setHostDetour true d) (straight_host_walk h)

theorem one_detour_walk_firsts (D : List DirectedHost) :
    (oneDetourWalk D).map DirectedHost.first=D.map DirectedHost.first := by
  cases D with
  | nil => rfl
  | cons d ds => simp [oneDetourWalk,List.map_map,set_host_detour_first]

theorem straight_walk_detour_count (D : List DirectedHost) :
    detourCount ((D.map (setHostDetour false)).map DirectedHost.route)=0 := by
  induction D with
  | nil => rfl
  | cons d ds ih => simpa [detourCount,setHostDetour] using ih

theorem one_detour_walk_count (d : DirectedHost) (ds : List DirectedHost) :
    detourCount ((oneDetourWalk (d::ds)).map DirectedHost.route)=1 := by
  have h := straight_walk_detour_count ds
  simpa [oneDetourWalk,detourCount,setHostDetour] using h

theorem one_detour_walk_realization {p q D} (hw : HostWalk p D q) (hne : D≠[])
    (hn : (D.map DirectedHost.first++[q]).Nodup) :
    ∃ P : FiniteSimplePath, HostPathAssembly P ((oneDetourWalk D).map DirectedHost.route) ∧
      P.vertex 0=scaledAnchor p ∧ P.vertex P.steps=scaledAnchor q ∧
      P.steps=2*(20*((oneDetourWalk D).map DirectedHost.route).length+2)+1 := by
  cases D with
  | nil => exact False.elim (hne rfl)
  | cons d ds =>
      have hw' := one_detour_host_walk hw
      have hn' : ((oneDetourWalk (d::ds)).map DirectedHost.first++[q]).Nodup := by
        rw [one_detour_walk_firsts]
        exact hn
      have hc := nonempty_host_walk_to_chain hw' (by simp [oneDetourWalk]) hn'
      exact simple_chain_one_detour_realization hc (one_detour_walk_count d ds)

/-- A shared host would give two distinct common vertices. -/
theorem chain_keys_apart_of_single_intersection {a b c d W V L M}
    (hl : SimpleHostChain a b W L) (hm : SimpleHostChain c d V M)
    (hs : ∀ x, x∈W → x∈V → ∀ y, y∈W → y∈V → x=y)
    (e) (he : e∈L) (f) (hf : f∈M) : hostKey e.host ≠ hostKey f.host := by
  intro hk
  have both : ∀ w, hostIncident e.host w → w∈W ∧ w∈V := by
    intro w hw
    exact ⟨simple_host_chain_incident_mem hl e he w hw,
      simple_host_chain_incident_mem hm f hf w ((same_host_key_incident _ _ hk w).mp hw)⟩
  have h₁ := both _ (Or.inl rfl)
  have h₂ := both _ (Or.inr rfl)
  exact host_start_ne_finish e.host (hs _ h₁.1 h₁.2 _ h₂.1 h₂.2)

theorem simple_chain_unique_routing {a b W L} (hc : SimpleHostChain a b W L) :
    UniqueRouting L := by
  induction hc with
  | single d =>
    intro e he f hf _ _
    obtain rfl := List.mem_singleton.mp he
    obtain rfl := List.mem_singleton.mp hf
    rfl
  | snoc h d hj hf ih =>
    have sep := (simple_host_chain_extend_separation h d hj hf).1
    intro e he f hF hs hd
    have hk : hostKey e.host=hostKey f.host := Prod.ext hs hd
    rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp hF with hF | hF
    · exact ih e he f hF hs hd
    · obtain rfl := List.mem_singleton.mp hF
      exact False.elim (sep e he hk)
    · obtain rfl := List.mem_singleton.mp he
      exact False.elim (sep f hF hk.symm)
    · rw [List.mem_singleton.mp he,List.mem_singleton.mp hF]

def familyChoice (R : List RoutedHost) (p : Point) (i : Nat) : Bool :=
  R.any (fun e => decide (hostKey e.host=(p,i)) && e.detour)

theorem marked_route_reconstruction (R : List RoutedHost) (hu : UniqueRouting R) :
    routeHostList (R.map RoutedHost.host) (familyChoice R)=R := by
  have pick : ∀ e, e∈R → familyChoice R e.host.start e.host.direction.val=e.detour := by
    intro e he
    cases hb : e.detour with
    | true =>
      apply List.any_eq_true.mpr
      exact ⟨e,he,by simp [hostKey,hb]⟩
    | false =>
      cases hh : familyChoice R e.host.start e.host.direction.val
      · rfl
      · obtain ⟨f,hf,h⟩ := List.any_eq_true.mp hh
        have hk : hostKey f.host=(e.host.start,e.host.direction.val) :=
          of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
        have heq := hu f hf e he (congrArg Prod.fst hk) (congrArg Prod.snd hk)
        have ht : f.detour=true := (Bool.and_eq_true_iff.mp h).2
        rw [ht,hb] at heq
        contradiction
  unfold routeHostList
  rw [List.map_map]
  apply Eq.trans _ (List.map_id R)
  apply List.map_congr_left
  intro e he
  change RoutedHost.mk e.host (familyChoice R e.host.start e.host.direction.val)=e
  rw [pick e he]

theorem family_marked_region_routes {α : Type} [DecidableEq α] (E : List α)
    (a b : α → Point) (W : α → List Point) (L : α → List RoutedHost)
    (hc : ∀ i, i∈E → SimpleHostChain (a i) (b i) (W i) (L i))
    (hs : ∀ i, i∈E → ∀ j, j∈E → i≠j →
      ∀ x, x∈W i → x∈W j → ∀ y, y∈W i → y∈W j → x=y) :
    routeHostList ((E.flatMap L).map RoutedHost.host) (familyChoice (E.flatMap L))=E.flatMap L := by
  apply marked_route_reconstruction
  intro e he f hf hx hd
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,hf⟩ := List.mem_flatMap.mp hf
  by_cases hij : i=j
  · subst j
    exact simple_chain_unique_routing (hc i hi) e he f hf hx hd
  · exact False.elim (chain_keys_apart_of_single_intersection (hc i hi) (hc j hj)
      (hs i hi j hj hij) e he f hf (Prod.ext hx hd))

/-- At a common grid point it suffices that either path visits just one side. -/
theorem slot_intersection_at_most_one (A B : List (Point × Bool))
    (grid : ∀ x, x∈A → x∈B → ∀ y, y∈A → y∈B → x.1=y.1)
    (ports : ∀ p, (p,false)∈A → (p,true)∈A → (p,false)∈B → (p,true)∉B) :
    ∀ x, x∈A.map hostSlot → x∈B.map hostSlot →
      ∀ y, y∈A.map hostSlot → y∈B.map hostSlot → x=y := by
  intro x hx hx' y hy hy'
  obtain ⟨⟨p,b⟩,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨z,hb,hez⟩ := List.mem_map.mp hx'
  obtain rfl := host_slot_injective _ _ hez
  obtain ⟨⟨q,c⟩,hc,rfl⟩ := List.mem_map.mp hy
  obtain ⟨z,hd,hez⟩ := List.mem_map.mp hy'
  obtain rfl := host_slot_injective _ _ hez
  have he : p=q := grid _ ha hb _ hc hd
  subst q
  cases b <;> cases c
  · rfl
  · exact False.elim (ports p ha hc hb hd)
  · exact False.elim (ports p hc ha hd hb)
  · rfl

structure GridEdgeInput where
  start : Point
  firstStep : GridDirection
  rest : List GridDirection
  entry : Bool
  finishSide : Bool

namespace GridEdgeInput
def dirs (g : GridEdgeInput) := g.firstStep::g.rest
def tags (g : GridEdgeInput) := generatedWalkTags g.start g.entry g.finishSide g.dirs
def walk (g : GridEdgeInput) := generateHostWalk g.start g.entry g.finishSide (fun _ _ => false) g.dirs
def routes (g : GridEdgeInput) := (oneDetourWalk g.walk).map DirectedHost.route

theorem marked_chain (g : GridEdgeInput) (hn : (gridWalkVertices g.start g.dirs).Nodup) :
    SimpleHostChain (hostSlot (g.start,g.entry))
      (hostSlot (gridWalkEnd g.start g.dirs,g.finishSide)) (g.tags.map hostSlot) g.routes := by
  have hw := generated_host_walk_correct g.dirs g.start g.entry g.finishSide (fun _ _ => false)
  have ne : g.walk≠[] := generated_host_walk_nonempty _ _ _ _ _ _
  have ne' : oneDetourWalk g.walk≠[] := by
    cases he : g.walk with
    | nil => exact False.elim (ne he)
    | cons d ds => simp [oneDetourWalk]
  have hn' := generated_walk_actual_vertices_nodup g.start g.entry g.finishSide (fun _ _ => false) g.dirs hn
  have h := nonempty_host_walk_to_chain (one_detour_host_walk hw) ne' (by
    rw [one_detour_walk_firsts]
    exact hn')
  simpa only [tags,routes,walk,one_detour_walk_firsts,generated_walk_vertex_identity] using h
end GridEdgeInput

theorem generated_family_global_choice {α : Type} [DecidableEq α] (E : List α)
    (g : α → GridEdgeInput)
    (hn : ∀ i, i∈E → (gridWalkVertices (g i).start (g i).dirs).Nodup)
    (hg : ∀ i, i∈E → ∀ j, j∈E → i≠j →
      ∀ x, x∈gridWalkVertices (g i).start (g i).dirs → x∈gridWalkVertices (g j).start (g j).dirs →
      ∀ y, y∈gridWalkVertices (g i).start (g i).dirs → y∈gridWalkVertices (g j).start (g j).dirs → x=y)
    (hp : ∀ i, i∈E → ∀ j, j∈E → i≠j → ∀ p,
      (p,false)∈(g i).tags → (p,true)∈(g i).tags → (p,false)∈(g j).tags → (p,true)∉(g j).tags) :
    let R := E.flatMap (fun i => (g i).routes)
    routeHostList (R.map RoutedHost.host) (familyChoice R)=R := by
  apply family_marked_region_routes E _ _ _ _ (fun i hi => (g i).marked_chain (hn i hi))
  intro i hi j hj hij
  apply slot_intersection_at_most_one _ _ ?_ (hp i hi j hj hij)
  intro x hxi hxj y hyi hyj
  exact hg i hi j hj hij _
    (generated_tag_origin _ _ _ _ _ hxi) (generated_tag_origin _ _ _ _ _ hxj) _
    (generated_tag_origin _ _ _ _ _ hyi) (generated_tag_origin _ _ _ _ _ hyj)

theorem marked_family_edge_exhaustiveness {α : Type} (E : List α) (g : α → GridEdgeInput)
    (P : α → FiniteSimplePath) (V : List Point)
    (ha : ∀ i, i∈E → HostPathAssembly (P i) (g i).routes)
    (hr : let R := E.flatMap (fun i => (g i).routes)
          routeHostList (R.map RoutedHost.host) (familyChoice R)=R) :
    let R := E.flatMap (fun i => (g i).routes)
    let A := fullGeneratedRegion V (R.map RoutedHost.host) (familyChoice R)
    ∀ p q, A p.1 p.2 → A q.1 q.2 → neighbor p q →
      ∃ i, i∈E ∧ SimplePathEdge (P i) p q := by
  intro R A p q hp hq hn
  apply assembled_generated_edge_exhaustive V (R.map RoutedHost.host) (familyChoice R)
    E P (fun i => (g i).routes) ha ?_ p q hp hq hn
  intro e he
  rw [hr] at he
  exact List.mem_flatMap.mp he

def oppositePort : GridDirection → GridDirection
  | .east => .west
  | .west => .east
  | .north => .south
  | .south => .north

theorem opposite_port_side (d : GridDirection) :
    gridExitSide (oppositePort d)=!(gridExitSide d) := by cases d <;> rfl

def terminalPort (incoming : GridDirection) : List GridDirection → GridDirection
  | [] => incoming
  | d::ds => terminalPort (oppositePort d) ds

theorem grid_end_mem (ds : List GridDirection) (p : Point) :
    gridWalkEnd p ds∈gridWalkVertices p ds := by
  induction ds generalizing p with
  | nil => simp [gridWalkEnd,gridWalkVertices]
  | cons d ds ih => exact List.mem_cons_of_mem _ (ih _)

theorem local_tag_sides (p : Point) (entry exit b : Bool) :
    (p,b)∈(visitSides entry exit).map (fun s => (p,s)) ↔ b=entry ∨ b=exit := by
  cases entry <;> cases exit <;> cases b <;> simp [visitSides]

theorem initial_endpoint_tags (g : GridEdgeInput) (b : Bool)
    (hn : (gridWalkVertices g.start g.dirs).Nodup) (h : (g.start,b)∈g.tags) :
    b=g.entry ∨ b=gridExitSide g.firstStep := by
  rcases List.mem_append.mp h with h | h
  · exact (local_tag_sides _ _ _ _).mp h
  · exact False.elim ((List.nodup_cons.mp hn).1 (generated_tag_origin g.rest _ _ _ _ h))

theorem final_endpoint_tags_aux (ds : List GridDirection) (p : Point) (incoming : GridDirection)
    (finishSide b : Bool) (hn : (gridWalkVertices p ds).Nodup)
    (h : (gridWalkEnd p ds,b)∈generatedWalkTags p (gridExitSide incoming) finishSide ds) :
    b=finishSide ∨ b=gridExitSide (terminalPort incoming ds) := by
  induction ds generalizing p incoming with
  | nil => exact ((local_tag_sides _ _ _ _).mp h).symm
  | cons d ds ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨s,_,he⟩ := List.mem_map.mp h
      have he' : p=gridWalkEnd (gridNext p d) ds := congrArg Prod.fst he
      have hm := grid_end_mem ds (gridNext p d)
      rw [← he'] at hm
      exact False.elim ((List.nodup_cons.mp hn).1 hm)
    · apply ih (gridNext p d) (oppositePort d) (List.nodup_cons.mp hn).2
      simpa only [opposite_port_side] using h

def repSide (P : Ports) : Bool := decide (cntA P<cntB P)
def portUsed (P : Ports) : GridDirection → Bool
  | .east => P.e
  | .west => P.w
  | .north => P.n
  | .south => P.s

theorem distinct_ports_cannot_both_cross (P : Ports) (i j : GridDirection)
    (h3 : cntA P+cntB P≤3) (hi : portUsed P i=true) (hj : portUsed P j=true)
    (hne : i≠j) : gridExitSide i=repSide P ∨ gridExitSide j=repSide P := by
  obtain ⟨w,s,e,n⟩ := P
  cases w <;> cases s <;> cases e <;> cases n <;>
    simp_all [cntA,cntB,bit,repSide] <;>
    cases i <;> cases j <;> simp_all [portUsed,gridExitSide]

/-- The terminal statement uses the physical port pointing back along the last step. -/
theorem final_endpoint_tags (g : GridEdgeInput) (b : Bool)
    (hn : (gridWalkVertices g.start g.dirs).Nodup)
    (h : (gridWalkEnd g.start g.dirs,b)∈g.tags) :
    b=g.finishSide ∨ b=gridExitSide (terminalPort (oppositePort g.firstStep) g.rest) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨s,_,he⟩ := List.mem_map.mp h
    have he' : g.start=gridWalkEnd (gridNext g.start g.firstStep) g.rest := congrArg Prod.fst he
    have hm := grid_end_mem g.rest (gridNext g.start g.firstStep)
    rw [← he'] at hm
    exact False.elim ((List.nodup_cons.mp hn).1 hm)
  · apply final_endpoint_tags_aux g.rest _ (oppositePort g.firstStep) _ _ (List.nodup_cons.mp hn).2
    simpa only [opposite_port_side] using h

inductive EndpointAt (g : GridEdgeInput) (P : Ports) : Point → GridDirection → Prop where
  | start (hr : g.entry=repSide P) : EndpointAt g P g.start g.firstStep
  | finish (hr : g.finishSide=repSide P) : EndpointAt g P (gridWalkEnd g.start g.dirs)
      (terminalPort (oppositePort g.firstStep) g.rest)

theorem endpoint_tag_allowed {g P p d} (he : EndpointAt g P p d)
    (hn : (gridWalkVertices g.start g.dirs).Nodup) (b : Bool) (hb : (p,b)∈g.tags) :
    b=repSide P ∨ b=gridExitSide d := by
  cases he with
  | start hr => simpa only [← hr] using initial_endpoint_tags g b hn hb
  | finish hr => simpa only [← hr] using final_endpoint_tags g b hn hb

theorem endpoint_cannot_share_two_slots {g f P p i j}
    (hg : EndpointAt g P p i) (hf : EndpointAt f P p j)
    (ng : (gridWalkVertices g.start g.dirs).Nodup) (nf : (gridWalkVertices f.start f.dirs).Nodup)
    (h3 : cntA P+cntB P≤3) (hi : portUsed P i=true) (hj : portUsed P j=true) (hne : i≠j)
    (g0 : (p,false)∈g.tags) (g1 : (p,true)∈g.tags) (f0 : (p,false)∈f.tags) (f1 : (p,true)∈f.tags) : False := by
  rcases distinct_ports_cannot_both_cross P i j h3 hi hj hne with h | h
  · have h0 := endpoint_tag_allowed hg ng false g0
    have h1 := endpoint_tag_allowed hg ng true g1
    rw [h] at h0 h1
    cases repSide P <;> simp_all
  · have h0 := endpoint_tag_allowed hf nf false f0
    have h1 := endpoint_tag_allowed hf nf true f1
    rw [h] at h0 h1
    cases repSide P <;> simp_all

/-- Hypotheses describe the grid drawing, its degree and its incident compass ports. -/
theorem global_choice_from_grid_ports {α : Type} [DecidableEq α] (E : List α)
    (g : α → GridEdgeInput) (ports : Point → Ports)
    (hn : ∀ i, i∈E → (gridWalkVertices (g i).start (g i).dirs).Nodup)
    (hg : ∀ i, i∈E → ∀ j, j∈E → i≠j →
      ∀ x, x∈gridWalkVertices (g i).start (g i).dirs → x∈gridWalkVertices (g j).start (g j).dirs →
      ∀ y, y∈gridWalkVertices (g i).start (g i).dirs → y∈gridWalkVertices (g j).start (g j).dirs → x=y)
    (hdeg : ∀ p, cntA (ports p)+cntB (ports p)≤3)
    (hends : ∀ i, i∈E → ∀ j, j∈E → i≠j → ∀ p,
      p∈gridWalkVertices (g i).start (g i).dirs → p∈gridWalkVertices (g j).start (g j).dirs →
      ∃ u v, EndpointAt (g i) (ports p) p u ∧ EndpointAt (g j) (ports p) p v ∧
        portUsed (ports p) u=true ∧ portUsed (ports p) v=true ∧ u≠v) :
    let R := E.flatMap (fun i => (g i).routes)
    routeHostList (R.map RoutedHost.host) (familyChoice R)=R := by
  apply generated_family_global_choice E g hn hg
  intro i hi j hj hij p a b c d
  obtain ⟨u,v,hu,hv,hpu,hpv,hne⟩ := hends i hi j hj hij p
    (generated_tag_origin _ _ _ _ _ a) (generated_tag_origin _ _ _ _ _ c)
  exact endpoint_cannot_share_two_slots hu hv (hn i hi) (hn j hj) (hdeg p) hpu hpv hne a b c d

theorem routed_anchor_incident (r : RoutedHost) (w : Point) (h : hostRoute r (scaledAnchor w)) :
    hostIncident r.host w := by
  by_cases ha : w=r.host.start
  · exact Or.inl ha
  by_cases hb : w=r.host.finish
  · exact Or.inr hb
  have hd := isolated_vertex_tube_separated w r.host.start (scaledAnchor w)
    r.host.direction.val r.host.direction.isLt ha hb (route_in_host_tube r _ h)
  have hz := (within_iff_dT (scaledAnchor w) (scaledAnchor w) 0).mp (by simp [within])
  omega

theorem generated_anchor_grid_origin (g : GridEdgeInput)
    (hn : (gridWalkVertices g.start g.dirs).Nodup) (P : FiniteSimplePath)
    (ha : HostPathAssembly P g.routes) (x : Point) (side : Bool) (s : Nat) (hs : s≤P.steps)
    (he : P.vertex s=scaledAnchor (hostSlot (x,side))) :
    x∈gridWalkVertices g.start g.dirs := by
  obtain ⟨r,hr,hw⟩ := assembled_vertex_on_host P g.routes ha s hs
  rw [he] at hw
  have hm := simple_host_chain_incident_mem (g.marked_chain hn) r hr _ (routed_anchor_incident r _ hw)
  obtain ⟨tag,htag,eq⟩ := List.mem_map.mp hm
  obtain rfl := host_slot_injective _ _ eq
  exact generated_tag_origin _ _ _ _ _ htag

theorem generated_original_vertex_exclusion (g : GridEdgeInput)
    (hn : (gridWalkVertices g.start g.dirs).Nodup) (P : FiniteSimplePath)
    (ha : HostPathAssembly P g.routes)
    (hp : P.vertex 0=scaledAnchor (hostSlot (g.start,g.entry)))
    (hq : P.vertex P.steps=scaledAnchor (hostSlot (gridWalkEnd g.start g.dirs,g.finishSide)))
    (x : Point) (side : Bool)
    (hsource : x∈gridWalkVertices g.start g.dirs →
      (x=g.start ∧ side=g.entry) ∨ (x=gridWalkEnd g.start g.dirs ∧ side=g.finishSide))
    (s : Nat) (hs0 : 0<s) (hs : s<P.steps) : scaledAnchor (hostSlot (x,side))≠P.vertex s := by
  intro he
  have hm := generated_anchor_grid_origin g hn P ha x side s (Nat.le_of_lt hs) he.symm
  rcases hsource hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hi := P.injective s 0 (Nat.le_of_lt hs) (Nat.zero_le _) (he.symm.trans hp.symm)
    omega
  · have hi := P.injective s P.steps (Nat.le_of_lt hs) (Nat.le_refl _) (he.symm.trans hq.symm)
    omega

theorem generated_pair_internal_separation (g f : GridEdgeInput)
    (ng : (gridWalkVertices g.start g.dirs).Nodup) (nf : (gridWalkVertices f.start f.dirs).Nodup)
    (P Q : FiniteSimplePath) (ha : HostPathAssembly P g.routes) (hb : HostPathAssembly Q f.routes)
    (h0 : P.vertex 0=scaledAnchor (hostSlot (g.start,g.entry)))
    (h1 : P.vertex P.steps=scaledAnchor (hostSlot (gridWalkEnd g.start g.dirs,g.finishSide)))
    (ports : Point → Ports) (deg : ∀ x, cntA (ports x)+cntB (ports x)≤3)
    (once : ∀ x, x∈gridWalkVertices g.start g.dirs → x∈gridWalkVertices f.start f.dirs →
      ∀ y, y∈gridWalkVertices g.start g.dirs → y∈gridWalkVertices f.start f.dirs → x=y)
    (ends : ∀ x, x∈gridWalkVertices g.start g.dirs → x∈gridWalkVertices f.start f.dirs →
      ∃ u v, EndpointAt g (ports x) x u ∧ EndpointAt f (ports x) x v ∧
      portUsed (ports x) u=true ∧ portUsed (ports x) v=true ∧ u≠v)
    (s t : Nat) (hs0 : 0<s) (hs : s<P.steps) (ht : t≤Q.steps) : P.vertex s≠Q.vertex t := by
  have originG : ∀ z, z∈g.tags → z.1∈gridWalkVertices g.start g.dirs :=
    generated_tag_origin _ _ _ _
  have originF : ∀ z, z∈f.tags → z.1∈gridWalkVertices f.start f.dirs :=
    generated_tag_origin _ _ _ _
  have single := slot_intersection_at_most_one g.tags f.tags
    (fun x h k y l m => once _ (originG x h) (originF x k) _ (originG y l) (originF y m))
    (by
      intro x a b c d
      obtain ⟨u,v,hu,hv,pu,pv,ne⟩ := ends x (originG _ a) (originF _ c)
      exact endpoint_cannot_share_two_slots hu hv ng nf (deg x) pu pv ne a b c d)
  apply chain_family_internal_separation (g.marked_chain ng) (f.marked_chain nf) P Q ha hb h0 h1
    (chain_keys_apart_of_single_intersection (g.marked_chain ng) (f.marked_chain nf) single) ?_ s t hs0 hs ht
  intro w hg hf
  obtain ⟨⟨x,b⟩,hx,rfl⟩ := List.mem_map.mp hg
  obtain ⟨z,hz,h⟩ := List.mem_map.mp hf
  obtain rfl := host_slot_injective _ _ h
  obtain ⟨u,v,hu,hv,pu,pv,ne⟩ := ends x (originG _ hx) (originF _ hz)
  have side : b=repSide (ports x) := by
    rcases distinct_ports_cannot_both_cross (ports x) u v (deg x) pu pv ne with k | k
    · simpa [k] using endpoint_tag_allowed hu ng b hx
    · simpa [k] using endpoint_tag_allowed hv nf b hz
  cases hu with
  | start hr => exact Or.inl (congrArg (fun k => hostSlot (_,k)) (side.trans hr.symm))
  | finish hr => exact Or.inr (congrArg (fun k => hostSlot (_,k)) (side.trans hr.symm))

/-- 独立坐标验收：不调用既有稳定性定理或见证表。 -/
theorem analytic_finite_junction_stable (a b c : Int) :
    StableRegion (finiteJunction a b c) := by
  intro x y
  constructor
  · intro h
    have h0 := h.1
    have h1 := h.2.1
    have h2 := h.2.2.1
    have h3 := h.2.2.2.1
    have h4 := h.2.2.2.2.1
    have h5 := h.2.2.2.2.2
    by_cases hr0 : 0 ≤ x ∧ y=0
    · clear h h1 h2 h3 h4 h5
      simp only [close,finiteJunction,finiteRay0,finiteRay2,finiteRay4,ray0,ray2,ray4] at h0 ⊢
      omega
    · by_cases hr2 : x ≤ 0 ∧ x+y=0
      · clear h h0 h1 h3 h4 h5
        simp only [close,finiteJunction,finiteRay0,finiteRay2,finiteRay4,ray0,ray2,ray4] at h2 ⊢
        omega
      · by_cases hr4 : x=0 ∧ y ≤ 0
        · clear h h0 h1 h2 h3 h5
          simp only [close,finiteJunction,finiteRay0,finiteRay2,finiteRay4,ray0,ray2,ray4] at h4 ⊢
          omega
        · by_cases hs : 0 < y ∧ 0 < x+y
          · clear h h0 h2 h3 h4 h5
            simp only [close,finiteJunction,finiteRay0,finiteRay2,finiteRay4,ray0,ray2,ray4] at h1 ⊢
            omega
          · by_cases ht : 0 < x ∧ y < 0
            · clear h h0 h1 h2 h3 h4
              simp only [close,finiteJunction,finiteRay0,finiteRay2,finiteRay4,ray0,ray2,ray4] at h5 ⊢
              omega
            · clear h h0 h1 h2 h4 h5
              simp only [close,finiteJunction,finiteRay0,finiteRay2,finiteRay4,ray0,ray2,ray4] at h3 ⊢
              omega
  · exact mem_implies_six_close (finiteJunction a b c) (x,y)

/-- 用已独立核查的模板明确构造模板外的未覆盖邻居。 -/
theorem analytic_finite_junction_witness (a b c x y : Int)
    (hp : ¬ finiteJunction a b c x y) :
    ∃ q : Point, neighbor (x,y) q ∧ ¬ close (finiteJunction a b c) q.1 q.2 := by
  have hn : ¬ allSix (close (finiteJunction a b c)) x y := by
    intro h
    exact hp ((analytic_finite_junction_stable a b c x y).mp h)
  by_cases h0 : close (finiteJunction a b c) (x+1) y
  · by_cases h1 : close (finiteJunction a b c) x (y+1)
    · by_cases h2 : close (finiteJunction a b c) (x-1) (y+1)
      · by_cases h3 : close (finiteJunction a b c) (x-1) y
        · by_cases h4 : close (finiteJunction a b c) x (y-1)
          · refine ⟨(x+1,y-1), ?_, ?_⟩
            · simp [neighbor]
            · intro h5
              exact hn ⟨h0,h1,h2,h3,h4,h5⟩
          · exact ⟨(x,y-1), by simp [neighbor], h4⟩
        · exact ⟨(x-1,y), by simp [neighbor], h3⟩
      · exact ⟨(x-1,y+1), by simp [neighbor], h2⟩
    · exact ⟨(x,y+1), by simp [neighbor], h1⟩
  · exact ⟨(x+1,y), by simp [neighbor], h0⟩

def simpleSelected (P : FiniteSimplePath) (Z : List Point) : List Nat :=
  (List.range (P.steps+1)).filter (fun i => decide (P.vertex i ∈ Z))

theorem mem_simple_selected (P : FiniteSimplePath) (Z : List Point) (i : Nat) :
    i ∈ simpleSelected P Z ↔ i ≤ P.steps ∧ P.vertex i ∈ Z := by
  simp [simpleSelected,Nat.lt_succ_iff]

theorem simple_selected_nodup (P : FiniteSimplePath) (Z : List Point) :
    (simpleSelected P Z).Nodup :=
  List.Sublist.nodup List.filter_sublist List.nodup_range

theorem simple_selected_cover (A : Region) (P : FiniteSimplePath) (Z : List Point)
    (hc : RegionVertexCover A Z)
    (hm : ∀ i, i ≤ P.steps → A (P.vertex i).1 (P.vertex i).2)
    (i : Nat) (hi : i < P.steps) :
    i ∈ simpleSelected P Z ∨ i+1 ∈ simpleSelected P Z := by
  have hs : i ≤ P.steps := by omega
  have ht : i+1 ≤ P.steps := by omega
  rcases hc _ _ (hm i hs) (hm (i+1) ht) (P.successive i hi) with h | h
  · exact Or.inl ((mem_simple_selected P Z i).mpr ⟨hs,h⟩)
  · exact Or.inr ((mem_simple_selected P Z (i+1)).mpr ⟨ht,h⟩)

def simpleOddPathCover (A : Region) (P : FiniteSimplePath) (Z : List Point)
    (hc : RegionVertexCover A Z)
    (hm : ∀ i, i ≤ P.steps → A (P.vertex i).1 (P.vertex i).2)
    (r : Nat) (hl : P.steps=2*r+1) : PathCover where
  r := r
  y := simpleSelected P Z
  hnd := simple_selected_nodup P Z
  hcov := by
    intro i hi
    exact simple_selected_cover A P Z hc hm i (by omega)

def simpleInternalPoints (P : FiniteSimplePath) (Z : List Point) (r : Nat) : List Point :=
  (Yint r (simpleSelected P Z)).map P.vertex

theorem simple_internal_length (P : FiniteSimplePath) (Z : List Point) (r : Nat) :
    (simpleInternalPoints P Z r).length=(Yint r (simpleSelected P Z)).length := by
  simp [simpleInternalPoints]

theorem simple_internal_nodup (P : FiniteSimplePath) (Z : List Point) (r : Nat) :
    (simpleInternalPoints P Z r).Nodup := by
  apply nodup_map_on_members
  · exact List.Sublist.nodup List.filter_sublist (simple_selected_nodup P Z)
  · intro a ha b hb he
    have ha' := ((mem_simple_selected P Z a).mp (List.mem_filter.mp ha).1).1
    have hb' := ((mem_simple_selected P Z b).mp (List.mem_filter.mp hb).1).1
    exact P.injective a b ha' hb' he

theorem simple_internal_subset (P : FiniteSimplePath) (Z : List Point) (r : Nat) :
    simpleInternalPoints P Z r ⊆ Z := by
  intro p hp
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
  have hz := ((mem_simple_selected P Z i).mp (List.mem_filter.mp hi).1).2
  rw [he] at hz
  exact hz

theorem whole_odd_path_lower (A : Region) (P : FiniteSimplePath) (Z : List Point)
    (hc : RegionVertexCover A Z)
    (hm : ∀ i, i ≤ P.steps → A (P.vertex i).1 (P.vertex i).2)
    (r : Nat) (hl : P.steps=2*r+1) :
    r ≤ (simpleInternalPoints P Z r).length := by
  rw [simple_internal_length]
  exact (simpleOddPathCover A P Z hc hm r hl).toCert.h_ge

theorem whole_odd_path_extra (A : Region) (P : FiniteSimplePath) (Z : List Point)
    (hc : RegionVertexCover A Z)
    (hm : ∀ i, i ≤ P.steps → A (P.vertex i).1 (P.vertex i).2)
    (r : Nat) (hl : P.steps=2*r+1)
    (h0 : P.vertex 0 ∉ Z) (hL : P.vertex P.steps ∉ Z) :
    r+1 ≤ (simpleInternalPoints P Z r).length := by
  rw [simple_internal_length]
  let pc := simpleOddPathCover A P Z hc hm r hl
  apply path_internal_ge_endpoints r (simpleSelected P Z) pc.hnd pc.hcov
  · intro h
    exact h0 ((mem_simple_selected P Z 0).mp h).2
  · intro h
    have hz := ((mem_simple_selected P Z (2*r+1)).mp h).2
    rw [← hl] at hz
    exact hL hz

/-- 原图端点标签与真实几何端点的选中关系对齐后，构造旧解码接口。 -/
def wholePathInstance (A : Region) (P : FiniteSimplePath) (Z : List Point)
    (hc : RegionVertexCover A Z)
    (hm : ∀ i, i ≤ P.steps → A (P.vertex i).1 (P.vertex i).2)
    (r : Nat) (hl : P.steps=2*r+1) (X : List Nat) (u v : Nat)
    (hu : u ∈ X ↔ P.vertex 0 ∈ Z)
    (hv : v ∈ X ↔ P.vertex P.steps ∈ Z) : PathInstance X where
  pc := simpleOddPathCover A P Z hc hm r hl
  u := u
  v := v
  hu := by simp [simpleOddPathCover,mem_simple_selected,← hu]
  hv := by simp [simpleOddPathCover,mem_simple_selected,← hl,← hv]

theorem whole_instance_cost (A : Region) (P : FiniteSimplePath) (Z : List Point)
    (hc : RegionVertexCover A Z)
    (hm : ∀ i, i ≤ P.steps → A (P.vertex i).1 (P.vertex i).2)
    (r : Nat) (hl : P.steps=2*r+1) (X : List Nat) (u v : Nat)
    (hu : u ∈ X ↔ P.vertex 0 ∈ Z) (hv : v ∈ X ↔ P.vertex P.steps ∈ Z) :
    (wholePathInstance A P Z hc hm r hl X u v hu hv).toCert.c =
      (simpleInternalPoints P Z r).length := by
  simp [wholePathInstance,PathInstance.toCert,simpleOddPathCover,simpleInternalPoints]

def selectedOriginal (n : Nat) (label : Nat → Point) (Z : List Point) : List Nat :=
  (List.range n).filter (fun i => decide (label i ∈ Z))

theorem mem_selected_original (n : Nat) (label : Nat → Point) (Z : List Point) (i : Nat) :
    i ∈ selectedOriginal n label Z ↔ i < n ∧ label i ∈ Z := by
  simp [selectedOriginal]

theorem selected_original_nodup (n : Nat) (label : Nat → Point) (Z : List Point) :
    (selectedOriginal n label Z).Nodup :=
  List.Sublist.nodup List.filter_sublist List.nodup_range

/-- 端点选中标志由实际坐标和选点定义推出，不再额外输入hu/hv。 -/
def labelledWholePathInstance (A : Region) (P : FiniteSimplePath) (Z : List Point)
    (hc : RegionVertexCover A Z)
    (hm : ∀ i, i ≤ P.steps → A (P.vertex i).1 (P.vertex i).2)
    (r : Nat) (hl : P.steps=2*r+1) (n : Nat) (label : Nat → Point) (u v : Nat)
    (hu : u < n) (hv : v < n)
    (hs : P.vertex 0 = label u) (ht : P.vertex P.steps = label v) :
    PathInstance (selectedOriginal n label Z) :=
  wholePathInstance A P Z hc hm r hl (selectedOriginal n label Z) u v
    (by simp [mem_selected_original,hu,hs])
    (by simp [mem_selected_original,hv,ht])

theorem mem_simple_internal (P : FiniteSimplePath) (Z : List Point) (r : Nat) (p : Point) :
    p ∈ simpleInternalPoints P Z r ↔ ∃ i,
      i ≤ P.steps ∧ P.vertex i ∈ Z ∧ 1 ≤ i ∧ i ≤ 2*r ∧ P.vertex i=p := by
  simp only [simpleInternalPoints,List.mem_map,Yint,List.mem_filter,
    mem_simple_selected,internalF,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨⟨hi,hz⟩,hl,hr⟩,he⟩
    exact ⟨i,hi,hz,hl,hr,he⟩
  · rintro ⟨i,hi,hz,hl,hr,he⟩
    exact ⟨i,⟨⟨hi,hz⟩,hl,hr⟩,he⟩

/-- 原顶点与所有内部点的不交性质推出预算，不假设预算本身。 -/
theorem whole_family_budget_le {α : Type} (E : List α)
    (P : α → FiniteSimplePath) (r : α → Nat)
    (n : Nat) (label : Nat → Point) (Z : List Point) (hZ : Z.Nodup)
    (hinj : ∀ i j, i<n → j<n → label i=label j → i=j)
    (hbranch : ∀ e, e∈E → ∀ i j, i<n → 1≤j → j≤2*r e →
      j≤(P e).steps → label i ≠ (P e).vertex j)
    (hpaths : E.Pairwise (fun e f => ∀ i j,
      1≤i → i≤2*r e → i≤(P e).steps →
      1≤j → j≤2*r f → j≤(P f).steps → (P e).vertex i ≠ (P f).vertex j)) :
    (selectedOriginal n label Z).length +
      (E.map (fun e => (simpleInternalPoints (P e) Z (r e)).length)).sum ≤ Z.length := by
  let X := selectedOriginal n label Z
  let B := X.map label
  let f := fun e => simpleInternalPoints (P e) Z (r e)
  have hBn : B.Nodup := by
    apply nodup_map_on_members
    · exact selected_original_nodup n label Z
    · intro i hi j hj he
      exact hinj i j ((mem_selected_original n label Z i).mp hi).1
        ((mem_selected_original n label Z j).mp hj).1 he
  have hBs : B ⊆ Z := by
    intro p hp
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
    have hh := ((mem_selected_original n label Z i).mp hi).2
    rw [he] at hh
    exact hh
  have hfd : E.Pairwise (fun e g => ∀ p, p∈f e → p∉f g) := by
    apply hpaths.imp
    intro e g h p hp hq
    obtain ⟨i,hi,_,hi0,hir,hip⟩ := (mem_simple_internal (P e) Z (r e) p).mp hp
    obtain ⟨j,hj,_,hj0,hjr,hjp⟩ := (mem_simple_internal (P g) Z (r g) p).mp hq
    exact h i j hi0 hir hi hj0 hjr hj (hip.trans hjp.symm)
  have hIn : (E.flatMap f).Nodup :=
    disjoint_family_flatMap_nodup E f (fun e _ => simple_internal_nodup (P e) Z (r e)) hfd
  have hBI : ∀ p, p∈B → p∉E.flatMap f := by
    intro p hp hq
    obtain ⟨i,hi,hip⟩ := List.mem_map.mp hp
    obtain ⟨e,he,hp'⟩ := List.mem_flatMap.mp hq
    obtain ⟨j,hj,_,hj0,hjr,hjp⟩ := (mem_simple_internal (P e) Z (r e) p).mp hp'
    exact hbranch e he i j ((mem_selected_original n label Z i).mp hi).1
      hj0 hjr hj (hip.trans hjp.symm)
  have hsub : B ++ E.flatMap f ⊆ Z := by
    intro p hp
    rcases List.mem_append.mp hp with hb | hi
    · exact hBs hb
    · obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hi
      exact simple_internal_subset (P e) Z (r e) he
  have hh := length_le_of_subset (nodup_append_of_nodup hBn hIn hBI) hsub hZ
  simpa [B,X,f,List.length_append,List.length_flatMap] using hh

/-- 同一真实覆盖的整条奇数路径族基线成本加原顶点成本下界。 -/
theorem whole_family_baseline_bound {α : Type} (E : List α)
    (P : α → FiniteSimplePath) (r : α → Nat)
    (A : Region) (n : Nat) (label : Nat → Point) (Z : List Point)
    (hZ : Z.Nodup) (hc : RegionVertexCover A Z)
    (hm : ∀ e, e∈E → ∀ i, i≤(P e).steps → A ((P e).vertex i).1 ((P e).vertex i).2)
    (hl : ∀ e, e∈E → (P e).steps=2*r e+1)
    (hinj : ∀ i j, i<n → j<n → label i=label j → i=j)
    (hbranch : ∀ e, e∈E → ∀ i j, i<n → 1≤j → j≤2*r e →
      j≤(P e).steps → label i ≠ (P e).vertex j)
    (hpaths : E.Pairwise (fun e f => ∀ i j,
      1≤i → i≤2*r e → i≤(P e).steps →
      1≤j → j≤2*r f → j≤(P f).steps → (P e).vertex i ≠ (P f).vertex j)) :
    (selectedOriginal n label Z).length + (E.map r).sum ≤ Z.length := by
  have hs := sum_map_le_on_members E r
    (fun e => (simpleInternalPoints (P e) Z (r e)).length)
    (fun e he => whole_odd_path_lower A (P e) Z hc (hm e he) (r e) (hl e he))
  have hb := whole_family_budget_le E P r n label Z hZ hinj hbranch hpaths
  omega

/-- 从实际覆盖大小和结构性不相交条件推出原图覆盖；没有输入抽象预算等价。 -/
theorem decode_from_realized_whole_paths {α : Type} (E : List α)
    (P : α → FiniteSimplePath) (r u v : α → Nat)
    (A : Region) (n : Nat) (label : Nat → Point) (Z : List Point) (k : Nat)
    (hZ : Z.Nodup) (hc : RegionVertexCover A Z)
    (hm : ∀ e i, i≤(P e).steps → A ((P e).vertex i).1 ((P e).vertex i).2)
    (hl : ∀ e, (P e).steps=2*r e+1)
    (hu : ∀ e, u e<n) (hv : ∀ e, v e<n)
    (hs : ∀ e, (P e).vertex 0=label (u e))
    (ht : ∀ e, (P e).vertex (P e).steps=label (v e))
    (hinj : ∀ i j, i<n → j<n → label i=label j → i=j)
    (hbranch : ∀ e, e∈E → ∀ i j, i<n → 1≤j → j≤2*r e →
      j≤(P e).steps → label i ≠ (P e).vertex j)
    (hpaths : E.Pairwise (fun e f => ∀ i j,
      1≤i → i≤2*r e → i≤(P e).steps →
      1≤j → j≤2*r f → j≤(P f).steps → (P e).vertex i ≠ (P f).vertex j))
    (hsize : Z.length ≤ (E.map r).sum+k) :
    ∃ X' : List Nat, IsVC (E.map (fun e => (u e,v e))) X' ∧ X'.length≤k := by
  let f := fun e => labelledWholePathInstance A (P e) Z hc (hm e) (r e) (hl e)
    n label (u e) (v e) (hu e) (hv e) (hs e) (ht e)
  let pis := E.map f
  have hb := whole_family_budget_le E P r n label Z hZ hinj hbranch hpaths
  have hbudget : (selectedOriginal n label Z).length +
      (E.map (fun e => (simpleInternalPoints (P e) Z (r e)).length)).sum ≤
      (E.map r).sum+k := by omega
  have hdecode := family_reverse_decode pis k (by
    simpa [pis,f,certsOf,labelledWholePathInstance,wholePathInstance,PathInstance.toCert,
      simpleOddPathCover,simpleInternalPoints,List.map_map] using hbudget)
  simpa [pis,f,certsOf,labelledWholePathInstance,wholePathInstance,PathInstance.toCert,
    simpleOddPathCover,edgeOf,List.map_map] using hdecode

def forwardMid (r : Nat) (left : Bool) : List Nat := if left then evens r else odds r

theorem forward_mid_length (r : Nat) (left : Bool) : (forwardMid r left).length=r := by
  cases left <;> simp [forwardMid,length_evens,length_odds]

theorem forward_mid_bounds (r i : Nat) (left : Bool) (hi : i∈forwardMid r left) :
    1≤i ∧ i≤2*r := by
  cases left <;> simp only [forwardMid,Bool.false_eq_true,ite_false,ite_true] at hi
  · obtain ⟨j,hj,he⟩ := mem_odds.mp hi
    omega
  · obtain ⟨j,hj,he⟩ := mem_evens.mp hi
    omega

theorem forward_step_indices (r i : Nat) (left : Bool) (hi : i<2*r+1) :
    (left=true ∧ i=0) ∨ (left=false ∧ i+1=2*r+1) ∨
      i∈forwardMid r left ∨ i+1∈forwardMid r left := by
  cases left
  · have h := hcov_right r i hi
    simp only [y_right,List.mem_append,List.mem_singleton] at h
    simp only [forwardMid,Bool.false_eq_true,ite_false]
    rcases h with (h | h) | (h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · omega
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl ⟨True.intro,h⟩)
  · have h := hcov_left r i hi
    simp only [y_left,List.mem_cons] at h
    simp only [forwardMid,ite_true]
    rcases h with (h | h) | (h | h)
    · exact Or.inl ⟨True.intro,h⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · omega
    · exact Or.inr (Or.inr (Or.inr h))

def forwardWholePoints {α : Type} (E : List α) (P : α → FiniteSimplePath)
    (r u : α → Nat) (label : Nat → Point) (X : List Nat) : List Point :=
  X.map label ++ E.flatMap (fun e =>
    (forwardMid (r e) (decide (u e∈X))).map (P e).vertex)

theorem forward_whole_length {α : Type} (E : List α) (P : α → FiniteSimplePath)
    (r u : α → Nat) (label : Nat → Point) (X : List Nat) :
    (forwardWholePoints E P r u label X).length=X.length+(E.map r).sum := by
  simp [forwardWholePoints,List.length_flatMap,forward_mid_length]

theorem forward_whole_step {α : Type} (E : List α) (P : α → FiniteSimplePath)
    (r u v : α → Nat) (label : Nat → Point) (X : List Nat)
    (e : α) (he : e∈E) (hl : (P e).steps=2*r e+1)
    (hs : (P e).vertex 0=label (u e)) (ht : (P e).vertex (P e).steps=label (v e))
    (hvc : u e∈X ∨ v e∈X) (i : Nat) (hi : i<(P e).steps) :
    (P e).vertex i∈forwardWholePoints E P r u label X ∨
    (P e).vertex (i+1)∈forwardWholePoints E P r u label X := by
  have hb : ∀ j, j∈X → label j∈forwardWholePoints E P r u label X := by
    intro j hj
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
  have hm : ∀ j, j∈forwardMid (r e) (decide (u e∈X)) →
      (P e).vertex j∈forwardWholePoints E P r u label X := by
    intro j hj
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
  have h := forward_step_indices (r e) i (decide (u e∈X)) (by omega)
  rcases h with ⟨hleft,hzero⟩ | ⟨hleft,hlast⟩ | hm0 | hm1
  · left
    rw [hzero,hs]
    exact hb _ (of_decide_eq_true hleft)
  · right
    have hv : v e∈X := hvc.resolve_left (of_decide_eq_false hleft)
    rw [hlast,← hl,ht]
    exact hb _ hv
  · exact Or.inl (hm i hm0)
  · exact Or.inr (hm (i+1) hm1)

/-- 边穷尽性是明确的几何条件；仅连续邻接不够推出本结论。 -/
theorem forward_whole_region_cover {α : Type} (E : List α) (P : α → FiniteSimplePath)
    (r u v : α → Nat) (label : Nat → Point) (X : List Nat) (A : Region)
    (hl : ∀ e, e∈E → (P e).steps=2*r e+1)
    (hs : ∀ e, e∈E → (P e).vertex 0=label (u e))
    (ht : ∀ e, e∈E → (P e).vertex (P e).steps=label (v e))
    (hvc : ∀ e, e∈E → u e∈X ∨ v e∈X)
    (hedges : ∀ p q, A p.1 p.2 → A q.1 q.2 → neighbor p q →
      ∃ e, e∈E ∧ ∃ i, i<(P e).steps ∧
        ((p=(P e).vertex i ∧ q=(P e).vertex (i+1)) ∨
         (q=(P e).vertex i ∧ p=(P e).vertex (i+1)))) :
    RegionVertexCover A (forwardWholePoints E P r u label X) := by
  intro p q hp hq hn
  obtain ⟨e,he,i,hi,horder⟩ := hedges p q hp hq hn
  have h := forward_whole_step E P r u v label X e he (hl e he) (hs e he) (ht e he) (hvc e he) i hi
  rcases horder with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact h.symm

theorem forward_whole_region_members {α : Type} (E : List α) (P : α → FiniteSimplePath)
    (r u : α → Nat) (label : Nat → Point) (X : List Nat) (A : Region)
    (hl : ∀ e, e∈E → (P e).steps=2*r e+1)
    (hb : ∀ i, i∈X → A (label i).1 (label i).2)
    (hm : ∀ e, e∈E → ∀ i, i≤(P e).steps → A ((P e).vertex i).1 ((P e).vertex i).2) :
    ∀ p, p∈forwardWholePoints E P r u label X → A p.1 p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hb' | hm'
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb'
    exact hb i hi
  · obtain ⟨e,he,hp'⟩ := List.mem_flatMap.mp hm'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp'
    have hi' := forward_mid_bounds (r e) i (decide (u e∈X)) hi
    have hlen := hl e he
    exact hm e he i (by omega)

theorem exists_nodup_same_points (L : List Point) :
    ∃ Z : List Point, Z.Nodup ∧ (∀ p, p∈Z ↔ p∈L) ∧ Z.length≤L.length := by
  induction L with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons a L ih =>
      obtain ⟨Z,hn,hm,hl⟩ := ih
      by_cases ha : a∈Z
      · refine ⟨Z,hn,?_,?_⟩
        · intro p
          constructor
          · intro hp
            exact List.mem_cons_of_mem a ((hm p).mp hp)
          · intro hp
            rcases List.mem_cons.mp hp with h | h
            · subst p
              exact ha
            · exact (hm p).mpr h
        · simp only [List.length_cons]
          omega
      · refine ⟨a::Z,?_,?_,?_⟩
        · apply List.pairwise_cons.mpr
          refine ⟨?_,hn⟩
          intro p hp he
          subst p
          exact ha hp
        · intro p
          simp only [List.mem_cons,hm]
        · simp only [List.length_cons]
          omega

theorem normalize_region_cover (A : Region) (L : List Point)
    (hc : RegionVertexCover A L) (hm : ∀ p, p∈L → A p.1 p.2) :
    ∃ Z : List Point, Z.Nodup ∧ (∀ p, p∈Z → A p.1 p.2) ∧
      RegionVertexCover A Z ∧ Z.length≤L.length := by
  obtain ⟨Z,hn,he,hl⟩ := exists_nodup_same_points L
  refine ⟨Z,hn,?_,?_,hl⟩
  · intro p hp
    exact hm p ((he p).mp hp)
  · intro p q hp hq hn'
    rcases hc p q hp hq hn' with h | h
    · exact Or.inl ((he p).mpr h)
    · exact Or.inr ((he q).mpr h)

/-- 正向预算定理；路径的边穷尽性仍是必须实例化的结构前提。 -/
theorem encode_to_realized_whole_paths {α : Type} (E : List α) (P : α → FiniteSimplePath)
    (r u v : α → Nat) (label : Nat → Point) (X : List Nat) (A : Region) (k : Nat)
    (hl : ∀ e, e∈E → (P e).steps=2*r e+1)
    (hs : ∀ e, e∈E → (P e).vertex 0=label (u e))
    (ht : ∀ e, e∈E → (P e).vertex (P e).steps=label (v e))
    (hvc : ∀ e, e∈E → u e∈X ∨ v e∈X)
    (hb : ∀ i, i∈X → A (label i).1 (label i).2)
    (hm : ∀ e, e∈E → ∀ i, i≤(P e).steps → A ((P e).vertex i).1 ((P e).vertex i).2)
    (hedges : ∀ p q, A p.1 p.2 → A q.1 q.2 → neighbor p q →
      ∃ e, e∈E ∧ ∃ i, i<(P e).steps ∧
        ((p=(P e).vertex i ∧ q=(P e).vertex (i+1)) ∨
         (q=(P e).vertex i ∧ p=(P e).vertex (i+1))))
    (hk : X.length≤k) :
    ∃ Z : List Point, Z.Nodup ∧ (∀ p, p∈Z → A p.1 p.2) ∧
      RegionVertexCover A Z ∧ Z.length≤(E.map r).sum+k := by
  have hc := forward_whole_region_cover E P r u v label X A hl hs ht hvc hedges
  have hm' := forward_whole_region_members E P r u label X A hl hb hm
  obtain ⟨Z,hn,hz,hc',hlen⟩ := normalize_region_cover A _ hc hm'
  refine ⟨Z,hn,hz,hc',?_⟩
  have he := forward_whole_length E P r u label X
  omega

def HasBoxCover (S : Point → Prop) (n : Nat) : Prop :=
  ∃ Z : List Point, Z.Nodup ∧ (∀ p, p ∈ Z → Cset S p) ∧
    (∀ e, inGS S e ↔ ∃ p, p ∈ Z ∧ boxEdge p e) ∧ Z.length ≤ n

def UVC (S : Point → Prop) (m : Nat) : Prop :=
  ∃ W : List Point, W.Nodup ∧ (∀ p, p ∈ W → Uset S p) ∧
    (∀ p q, Uset S p → Uset S q → neighbor p q → p ∈ W ∨ q ∈ W) ∧ W.length ≤ m

def HasOriginalVC (E : List (Nat × Nat)) (k : Nat) : Prop :=
  ∃ X : List Nat, IsVC E X ∧ X.length ≤ k

theorem hasBoxCover_iff_uvc (S : Point → Prop) (Flist : List Point) (m : Nat)
    (hF : ∀ p, Fset S p ↔ p ∈ Flist) (hFnd : Flist.Nodup) :
    HasBoxCover S (Flist.length + m) ↔ UVC S m :=
  lemma1_budget_iff S Flist m hF hFnd

/-- 候选主定理的算术核心。

`hgeom` 是**尚未形式化的几何接口**：
它说的是残余蜂窝图 T[U] 的顶点覆盖预算与细分路径族的原图顶点覆盖预算一致
（即 `vc(T[U]) = R + vc(H)` 这一几何桥）。本文件不证明 `hgeom`；
它对应稿件第 5 节（引理 3）与第 4 节（蜂窝嵌入）尚未机检的部分。
NP 成员性/困难性与复杂度类定义也未在 Lean 中形式化。 -/
theorem main_reduction_core (S : Point → Prop) (Flist : List Point)
    (specs : List EdgeSpec) (R k : Nat)
    (hF : ∀ p, Fset S p ↔ p ∈ Flist) (hFnd : Flist.Nodup)
    (hgeom : UVC S (R + k) ↔ HasOriginalVC (specs.map (fun s => (s.u, s.v))) k) :
    HasBoxCover S (Flist.length + R + k) ↔
      HasOriginalVC (specs.map (fun s => (s.u, s.v))) k := by
  rw [show Flist.length + R + k = Flist.length + (R + k) from by omega]
  rw [hasBoxCover_iff_uvc S Flist (R + k) hF hFnd]
  exact hgeom

def HasBoxCoverExact (S : Point → Prop) (n : Nat) : Prop :=
  ∃ Z : List Point, Z.Nodup ∧ (∀ p, p ∈ Z → Cset S p) ∧
    (∀ e, inGS S e ↔ ∃ p, p ∈ Z ∧ boxEdge p e) ∧ Z.length = n

/-- §6 的“恰好 K”补点：在候选总数 ≥ K 时，≤K 覆盖可补成恰好 K 个不同方框。 -/
theorem hasBoxCoverExact_iff_le (S : Point → Prop) (Clist : List Point) (n : Nat)
    (hC : ∀ p, Cset S p ↔ p ∈ Clist) (hCnd : Clist.Nodup) :
    HasBoxCoverExact S n ↔ HasBoxCover S n ∧ n ≤ Clist.length := by
  constructor
  · rintro ⟨Z, hZnd, hZC, hcov, hlen⟩
    refine ⟨⟨Z, hZnd, hZC, hcov, by omega⟩, ?_⟩
    have hsub : Z ⊆ Clist := fun p hp => (hC p).mp (hZC p hp)
    have := length_le_of_subset hZnd hsub hCnd
    omega
  · rintro ⟨⟨Z, hZnd, hZC, hcov, hle⟩, hn⟩
    have hsub : Z ⊆ Clist := fun p hp => (hC p).mp (hZC p hp)
    obtain ⟨Z', hZ'nd, hZsub, hZ'C, hlen⟩ :=
      exists_exact_size (C := Clist) (Z := Z) (K := n) hCnd hZnd hsub hle hn
    have hZ'Cset : ∀ p, p ∈ Z' → Cset S p := fun p hp => (hC p).mpr (hZ'C hp)
    have hFU := (cover_iff_F_U S Z hZC).mp hcov
    refine ⟨Z', hZ'nd, hZ'Cset, ?_, hlen⟩
    exact (cover_iff_F_U S Z' hZ'Cset).mpr
      ⟨fun p hp => hZsub (hFU.1 p hp),
       fun p q hpU hqU hpq => by
         rcases hFU.2 p q hpU hqU hpq with hp | hq
         · exact Or.inl (hZsub hp)
         · exact Or.inr (hZsub hq)⟩

/-- 恰好 K 版本的主定理（条件性）：在几何接口 `hgeom` 下，
方形覆盖恰好 K 个方框 ↔ 原图存在 ≤k 的顶点覆盖且 K 不超过候选总数。 -/
theorem main_reduction_exact (S : Point → Prop) (Flist Clist : List Point)
    (specs : List EdgeSpec) (R k : Nat)
    (hF : ∀ p, Fset S p ↔ p ∈ Flist) (hFnd : Flist.Nodup)
    (hC : ∀ p, Cset S p ↔ p ∈ Clist) (hCnd : Clist.Nodup)
    (hgeom : UVC S (R + k) ↔ HasOriginalVC (specs.map (fun s => (s.u, s.v))) k) :
    HasBoxCoverExact S (Flist.length + R + k) ↔
      (HasOriginalVC (specs.map (fun s => (s.u, s.v))) k ∧
        Flist.length + R + k ≤ Clist.length) := by
  rw [hasBoxCoverExact_iff_le S Clist (Flist.length + R + k) hC hCnd]
  rw [main_reduction_core S Flist specs R k hF hFnd hgeom]

/-- Combinatorial conditions on a supplied unit-grid drawing. -/
structure GridDrawing (α : Type) where
  edges : List α
  allEdges : ∀ e, e∈edges
  noRepeats : edges.Nodup
  n : Nat
  pos : Nat → Point
  injOn : ∀ i j, i<n → j<n → pos i=pos j → i=j
  ports : Point → Ports
  degree : ∀ x, cntA (ports x)+cntB (ports x)≤3
  g : α → GridEdgeInput
  u : α → Nat
  v : α → Nat
  ub : ∀ e, u e<n
  vb : ∀ e, v e<n
  startAt : ∀ e, (g e).start=pos (u e)
  endAt : ∀ e, gridWalkEnd (g e).start (g e).dirs=pos (v e)
  startSide : ∀ e, (g e).entry=repSide (ports (pos (u e)))
  endSide : ∀ e, (g e).finishSide=repSide (ports (pos (v e)))
  simple : ∀ e, (gridWalkVertices (g e).start (g e).dirs).Nodup
  labels : ∀ e i, i<n → pos i∈gridWalkVertices (g e).start (g e).dirs → i=u e ∨ i=v e
  once : ∀ i j, i≠j → ∀ x, x∈gridWalkVertices (g i).start (g i).dirs →
    x∈gridWalkVertices (g j).start (g j).dirs → ∀ y, y∈gridWalkVertices (g i).start (g i).dirs →
    y∈gridWalkVertices (g j).start (g j).dirs → x=y
  meeting : ∀ i j, i≠j → ∀ x, x∈gridWalkVertices (g i).start (g i).dirs →
    x∈gridWalkVertices (g j).start (g j).dirs →
    ∃ s t, EndpointAt (g i) (ports x) x s ∧ EndpointAt (g j) (ports x) x t ∧
      portUsed (ports x) s=true ∧ portUsed (ports x) t=true ∧ s≠t

namespace GridDrawing
variable {α : Type}
def slot (D : GridDrawing α) (i : Nat) := hostSlot (D.pos i,repSide (D.ports (D.pos i)))
def marks (D : GridDrawing α) := D.edges.flatMap (fun e => (D.g e).routes)
def region (D : GridDrawing α) := fullGeneratedRegion ((List.range D.n).map D.slot)
  (D.marks.map RoutedHost.host) (familyChoice D.marks)
def boxes (D : GridDrawing α) : Point → Prop := fun p => close D.region p.1 p.2
def offset (D : GridDrawing α) (e : α) := 20*(D.g e).routes.length+2

private theorem drawing_budget_and_equivalence (D : GridDrawing α) (k : Nat) :
    (∀ Z : List Point, Z.Nodup → (∀ p, D.region p.1 p.2 → p∈Z) →
      D.n+(D.edges.map D.offset).sum≤Z.length) ∧
    (UVC D.boxes ((D.edges.map D.offset).sum+k) ↔
      HasOriginalVC (D.edges.map (fun e => (D.u e,D.v e))) k) := by
  classical
  let label := fun i => scaledAnchor (D.slot i)
  have eqU : ∀ p, Uset D.boxes p ↔ D.region p.1 p.2 :=
    full_generated_residual_eq _ _ _
  have hr : routeHostList (D.marks.map RoutedHost.host) (familyChoice D.marks)=D.marks :=
    global_choice_from_grid_ports D.edges D.g D.ports (fun e _ => D.simple e)
      (fun i _ j _ => D.once i j) D.degree (fun i _ j _ => D.meeting i j)
  have paths (e : α) := one_detour_walk_realization
    (generated_host_walk_correct (D.g e).dirs (D.g e).start (D.g e).entry (D.g e).finishSide (fun _ _ => false))
    (generated_host_walk_nonempty _ _ _ _ (D.g e).firstStep (D.g e).rest)
    (generated_walk_actual_vertices_nodup _ _ _ _ _ (D.simple e))
  let P := fun e => Classical.choose (paths e)
  have assm (e) : HostPathAssembly (P e) (D.g e).routes := (Classical.choose_spec (paths e)).1
  have ends (e) := (Classical.choose_spec (paths e)).2
  have start (e) : (P e).vertex 0=label (D.u e) := by
    exact (ends e).1.trans (by rw [D.startAt,D.startSide]; rfl)
  have finish (e) : (P e).vertex (P e).steps=label (D.v e) := by
    exact (ends e).2.1.trans (by rw [D.endAt,D.endSide]; rfl)
  have len (e) : (P e).steps=2*D.offset e+1 := (ends e).2.2
  have members (e i) (hi : i≤(P e).steps) : D.region ((P e).vertex i).1 ((P e).vertex i).2 := by
    obtain ⟨r,hm,hp⟩ := assembled_vertex_on_host _ _ (assm e) i hi
    apply Or.inr
    refine ⟨r,?_,hp⟩
    rw [hr]
    exact List.mem_flatMap.mpr ⟨e,D.allEdges e,hm⟩
  have hinj : ∀ i j, i<D.n → j<D.n → label i=label j → i=j := by
    intro i j hi hj he
    apply D.injOn i j hi hj
    change scaledAnchor (D.slot i)=scaledAnchor (D.slot j) at he
    have hd : D.slot i=D.slot j := by
      apply Prod.ext <;> simp only [scaledAnchor,Prod.mk.injEq] at he <;> omega
    exact congrArg Prod.fst (host_slot_injective (D.pos i,_) (D.pos j,_) hd)
  have branch : ∀ e, e∈D.edges → ∀ i j, i<D.n → 1≤j → j≤2*D.offset e → j≤(P e).steps → label i≠(P e).vertex j := by
    intro e _ i j hi hj hupper _
    have hlen := len e
    apply generated_original_vertex_exclusion (D.g e) (D.simple e) (P e) (assm e)
      (ends e).1 (ends e).2.1 (D.pos i) _ ?_ j (by omega) (by omega)
    intro hm
    rcases D.labels e i hi hm with h | h
    · subst i
      exact Or.inl ⟨(D.startAt e).symm,(D.startSide e).symm⟩
    · subst i
      exact Or.inr ⟨(D.endAt e).symm,(D.endSide e).symm⟩
  have apart : D.edges.Pairwise (fun e f => ∀ i j, 1≤i → i≤2*D.offset e → i≤(P e).steps → 1≤j → j≤2*D.offset f → j≤(P f).steps → (P e).vertex i≠(P f).vertex j) := by
    apply List.Pairwise.imp_of_mem _ D.noRepeats
    intro e f _ _ hef i j h0 h1 _ _ _ hj
    have hl := len e
    exact generated_pair_internal_separation _ _ (D.simple e) (D.simple f) _ _
      (assm e) (assm f) (ends e).1 (ends e).2.1 D.ports D.degree (D.once e f hef)
      (D.meeting e f hef) i j (by omega) (by omega) hj
  constructor
  · intro Z hZ allZ
    have allLabels (i) (hi : i<D.n) : label i∈Z := allZ _ (full_generated_contains_vertex
      _ _ _ (D.slot i) (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    have sel : selectedOriginal D.n label Z=List.range D.n :=
      List.filter_eq_self.mpr (fun i hi => decide_eq_true (allLabels i (List.mem_range.mp hi)))
    have count := whole_family_baseline_bound D.edges P D.offset D.region D.n label Z hZ
      (fun p _ hp _ _ => Or.inl (allZ p hp)) (fun e _ => members e) (fun e _ => len e)
      hinj branch apart
    simpa only [sel,List.length_range] using count
  · constructor
    · rintro ⟨Z,hn,_,hz,hk⟩
      apply decode_from_realized_whole_paths D.edges P D.offset D.u D.v D.region D.n label Z k hn
        (fun p q hp hq => hz p q ((eqU p).mpr hp) ((eqU q).mpr hq)) members len D.ub D.vb start finish
        hinj branch apart hk
    · rintro ⟨X,hvc,hk⟩
      let Y := X.filter (fun i => decide (i<D.n))
      have hY (i) (hi : i<D.n) (hx : i∈X) : i∈Y :=
        List.mem_filter.mpr ⟨hx,decide_eq_true hi⟩
      have cov (e) (he : e∈D.edges) : D.u e∈Y ∨ D.v e∈Y := by
        rcases hvc _ (List.mem_map.mpr ⟨e,he,rfl⟩) with h | h
        · exact Or.inl (hY _ (D.ub e) h)
        · exact Or.inr (hY _ (D.vb e) h)
      have hb (i) (hi : i∈Y) : D.region (label i).1 (label i).2 := by
        have hb' : i<D.n := of_decide_eq_true (List.mem_filter.mp hi).2
        exact full_generated_contains_vertex _ _ _ (D.slot i)
          (List.mem_map.mpr ⟨i,List.mem_range.mpr hb',rfl⟩)
      have hy : Y.length≤k := Nat.le_trans (List.length_filter_le _ _) hk
      obtain ⟨Z,hn,hm,hz,hk'⟩ := encode_to_realized_whole_paths D.edges P D.offset D.u D.v
        label Y D.region k (fun e _ => len e) (fun e _ => start e) (fun e _ => finish e) cov hb
        (fun e _ => members e) (marked_family_edge_exhaustiveness D.edges D.g P _
          (fun e _ => assm e) hr) hy
      exact ⟨Z,hn,fun p hp => (eqU p).mpr (hm p hp),
        fun p q hp hq => hz p q ((eqU p).mp hp) ((eqU q).mp hq),hk'⟩
theorem residual_equivalence (D : GridDrawing α) (k : Nat) :
    UVC D.boxes ((D.edges.map D.offset).sum+k) ↔
      HasOriginalVC (D.edges.map (fun e => (D.u e,D.v e))) k :=
  (drawing_budget_and_equivalence D k).2

theorem exact_cover_equivalence (D : GridDrawing α) (F C : List Point) (k : Nat)
    (hF : ∀ p, Fset D.boxes p ↔ p∈F) (nF : F.Nodup)
    (hC : ∀ p, Cset D.boxes p ↔ p∈C) (nC : C.Nodup) :
    let K := F.length+((D.edges.map D.offset).sum+k)
    HasBoxCoverExact D.boxes K ↔
      HasOriginalVC (D.edges.map (fun e => (D.u e,D.v e))) k ∧ K≤C.length := by
  dsimp only
  rw [hasBoxCoverExact_iff_le D.boxes C _ hC nC,
      hasBoxCover_iff_uvc D.boxes F _ hF nF,D.residual_equivalence]
theorem candidate_capacity (D : GridDrawing α) (F C : List Point)
    (hF : ∀ p, Fset D.boxes p ↔ p∈F) (nF : F.Nodup)
    (hC : ∀ p, Cset D.boxes p ↔ p∈C) (nC : C.Nodup) :
    F.length+((D.edges.map D.offset).sum+D.n)≤C.length := by
  classical
  let Z := C.filter (fun p => decide (p∉F))
  have nZ : Z.Nodup := List.Sublist.nodup List.filter_sublist nC
  have every (p) (hp : D.region p.1 p.2) : p∈Z := by
    have hu : Uset D.boxes p := (full_generated_residual_eq _ _ _ p).mpr hp
    apply List.mem_filter.mpr
    exact ⟨(hC p).mp hu.1,decide_eq_true (fun hf => ((hF p).mpr hf).2 hu.2)⟩
  have bound := (drawing_budget_and_equivalence D 0).1 Z nZ every
  have nd : (F++Z).Nodup := nodup_append_of_nodup nF nZ (by
    intro p hf hz
    exact (of_decide_eq_true (List.mem_filter.mp hz).2) hf)
  have sub : F++Z ⊆ C := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact (hC p).mp ((hF p).mpr h).1
    · exact (List.mem_filter.mp h).1
  have sz := length_le_of_subset nd sub nC
  rw [List.length_append] at sz
  omega

theorem exact_cover_normalized (D : GridDrawing α) (F C : List Point) (k : Nat) (hk : k≤D.n)
    (hF : ∀ p, Fset D.boxes p ↔ p∈F) (nF : F.Nodup)
    (hC : ∀ p, Cset D.boxes p ↔ p∈C) (nC : C.Nodup) :
    HasBoxCoverExact D.boxes (F.length+((D.edges.map D.offset).sum+k)) ↔
      HasOriginalVC (D.edges.map (fun e => (D.u e,D.v e))) k := by
  have cap := D.candidate_capacity F C hF nF hC nC
  have hk' : F.length+((D.edges.map D.offset).sum+k)≤C.length := by omega
  exact (D.exact_cover_equivalence F C k hF nF hC nC).trans (and_iff_left hk')
end GridDrawing

def uniquePoints : List Point → List Point
  | [] => []
  | p::ps => let t := uniquePoints ps; if p∈t then t else p::t

theorem unique_points_spec (L : List Point) :
    (uniquePoints L).Nodup ∧ ∀ x, x∈uniquePoints L ↔ x∈L := by
  induction L with
  | nil => simp [uniquePoints]
  | cons a L ih =>
    by_cases h : a∈uniquePoints L
    · simp only [uniquePoints,if_pos h]
      refine ⟨ih.1,?_⟩
      intro x
      by_cases hx : x=a
      · subst x
        simp [h]
      · simp [hx,ih.2]
    · simp [uniquePoints,h,ih.1,ih.2]

def halo (p : Point) : List Point :=
  [p,(p.1+1,p.2),(p.1,p.2+1),(p.1-1,p.2+1),(p.1-1,p.2),(p.1,p.2-1),(p.1+1,p.2-1)]

theorem halo_symmetric (p q : Point) : p∈halo q ↔ q∈halo p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp [halo,Prod.mk.injEq] <;> omega

namespace GridDrawing
variable {α : Type}
def regionList (D : GridDrawing α) : List Point :=
  (List.range D.n).map (fun i => scaledAnchor (D.slot i)) ++
  (routeHostList (D.marks.map RoutedHost.host) (familyChoice D.marks)).flatMap (fun e =>
    (List.range (routeSteps e.detour+1)).map (routeVertex e))

theorem mem_region_list (D : GridDrawing α) (p : Point) : p∈D.regionList ↔ D.region p.1 p.2 := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact full_generated_contains_vertex _ _ _ _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    · obtain ⟨e,he,h⟩ := List.mem_flatMap.mp h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨e,he,(host_route_iff_vertex _ _).mpr ⟨t,Nat.le_of_lt_succ (List.mem_range.mp ht),rfl⟩⟩
  · intro h
    rcases h with ⟨v,hv,he⟩ | ⟨e,he,hr⟩
    · obtain ⟨i,hi,hv'⟩ := List.mem_map.mp ((mem_isolated_vertices _ _ v).mp hv).1
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,by rw [hv'];exact he.symm⟩)
    · obtain ⟨t,ht,heq⟩ := (host_route_iff_vertex e p).mp hr
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr
        ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le ht),heq.symm⟩⟩)

def candidates (D : GridDrawing α) := uniquePoints (D.regionList.flatMap halo)
def forced (D : GridDrawing α) := D.candidates.filter (fun p => decide (p∉D.regionList))

theorem candidates_spec (D : GridDrawing α) (p : Point) : Cset D.boxes p ↔ p∈D.candidates := by
  have hc : Cset D.boxes p ↔ close D.region p.1 p.2 := full_generated_candidate_eq _ _ _ p
  rw [hc]
  change close D.region p.1 p.2 ↔ p∈uniquePoints (D.regionList.flatMap halo)
  rw [(unique_points_spec _).2,List.mem_flatMap]
  have h : (∃ a, a∈D.regionList ∧ p∈halo a) ↔ ∃ a, a∈halo p ∧ D.region a.1 a.2 := by
    constructor
    · rintro ⟨a,ha,hp⟩
      exact ⟨a,(halo_symmetric p a).mp hp,(D.mem_region_list a).mp ha⟩
    · rintro ⟨a,ha,hp⟩
      exact ⟨a,(D.mem_region_list a).mpr hp,(halo_symmetric p a).mpr ha⟩
  rw [h]
  simp [halo,close]

theorem forced_spec (D : GridDrawing α) (p : Point) : Fset D.boxes p ↔ p∈D.forced := by
  have eqU : Uset D.boxes p ↔ D.region p.1 p.2 := full_generated_residual_eq _ _ _ p
  simp only [forced,List.mem_filter,decide_eq_true_eq,← D.candidates_spec,D.mem_region_list]
  constructor
  · intro hf
    exact ⟨hf.1,fun hr => hf.2 ((eqU.mpr hr).2)⟩
  · rintro ⟨hc,hn⟩
    exact (Cset_cases _ _ hc).resolve_right (fun hu => hn (eqU.mp hu))

theorem exact_cover_of_drawing (D : GridDrawing α) (k : Nat) (hk : k≤D.n) :
    HasBoxCoverExact D.boxes (D.forced.length+((D.edges.map D.offset).sum+k)) ↔
      HasOriginalVC (D.edges.map (fun e => (D.u e,D.v e))) k := by
  have nc : D.candidates.Nodup := (unique_points_spec _).1
  exact D.exact_cover_normalized _ _ k hk D.forced_spec
    (List.Sublist.nodup List.filter_sublist nc) D.candidates_spec nc

theorem exact_cover_arbitrary_budget (D : GridDrawing α) (k : Nat) :
    HasBoxCoverExact D.boxes (D.forced.length+((D.edges.map D.offset).sum+min k D.n)) ↔
      HasOriginalVC (D.edges.map (fun e => (D.u e,D.v e))) k := by
  rw [D.exact_cover_of_drawing _ (Nat.min_le_right _ _)]
  constructor
  · rintro ⟨X,hX,hl⟩
    exact ⟨X,hX,Nat.le_trans hl (Nat.min_le_left _ _)⟩
  · intro h
    by_cases hk : k≤D.n
    · simpa [Nat.min_eq_left hk] using h
    · refine ⟨List.range D.n,?_,by simp; omega⟩
      intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      exact Or.inl (List.mem_range.mpr (D.ub i))
end GridDrawing

def brickAnchor (p : Point) : Point := (2*p.1+p.2,2*p.2)
def brickIndex (a : Point) : Point := ((a.1-a.2/2)/2,a.2/2)
theorem brick_index_anchor (p : Point) : brickIndex (brickAnchor p)=p := by
  apply Prod.ext <;> simp only [brickIndex,brickAnchor] <;> omega

/-- A square at an arbitrary integer lower-left corner. -/
def integerBoxEdge (a : Point) : Edge → Prop
  | .h x y => (x=a.1 ∨ x=a.1+1) ∧ (y=a.2 ∨ y=a.2+2)
  | .v x y => (x=a.1 ∨ x=a.1+2) ∧ (y=a.2 ∨ y=a.2+1)

theorem integer_box_at_brick (p : Point) (e : Edge) :
    integerBoxEdge (brickAnchor p) e ↔ boxEdge p e := by
  cases e <;> simp only [integerBoxEdge,brickAnchor,boxEdge,boxEdgeH,boxEdgeV] <;> omega

theorem legal_integer_anchor (S : Point → Prop) (a : Point)
    (hh : inGS S (.h a.1 a.2)) (hv : inGS S (.v a.1 a.2)) :
    brickAnchor (brickIndex a)=a := by
  obtain ⟨p,_,hp⟩ := hh
  obtain ⟨q,_,hq⟩ := hv
  apply Prod.ext <;> simp only [brickAnchor,brickIndex,boxEdge,boxEdgeH,boxEdgeV] at * <;> omega

def IntegerSquareCover (G : Edge → Prop) (K : Nat) : Prop :=
  ∃ A : List Point, A.Nodup ∧ A.length=K ∧
    ∀ e, G e ↔ ∃ a, a∈A ∧ integerBoxEdge a e

theorem integer_square_cover_iff (S : Point → Prop) (K : Nat) :
    IntegerSquareCover (inGS S) K ↔ HasBoxCoverExact S K := by
  constructor
  · rintro ⟨A,hn,hl,hG⟩
    have legal (a) (ha : a∈A) : brickAnchor (brickIndex a)=a :=
      legal_integer_anchor S a ((hG _).mpr ⟨a,ha,by simp [integerBoxEdge]⟩)
        ((hG _).mpr ⟨a,ha,by simp [integerBoxEdge]⟩)
    have edge (a) (ha : a∈A) (e) : integerBoxEdge a e ↔ boxEdge (brickIndex a) e := by
      have eq := integer_box_at_brick (brickIndex a) e
      rwa [legal a ha] at eq
    have cov (e) : inGS S e ↔ ∃ p, p∈A.map brickIndex ∧ boxEdge p e := by
      rw [hG]
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,(edge a ha e).mp h⟩
      · rintro ⟨p,hp,h⟩
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
        exact ⟨a,ha,(edge a ha e).mpr h⟩
    refine ⟨A.map brickIndex,nodup_map_on_members _ _ hn ?_,?_,cov,by simpa using hl⟩
    · intro a ha b hb he
      exact (legal a ha).symm.trans ((congrArg brickAnchor he).trans (legal b hb))
    · intro p hp
      apply (legal_iff_candidate S p).mp
      have h (e) (he : boxEdge p e) := (cov e).mpr ⟨p,hp,he⟩
      exact ⟨h _ (boxEdge_e0 p),h _ (boxEdge_e1 p),h _ (boxEdge_e2 p),h _ (boxEdge_e3 p),
        h _ (boxEdge_e4 p),h _ (boxEdge_e5 p),h _ (boxEdge_e6 p),h _ (boxEdge_e7 p)⟩
  · rintro ⟨Z,hn,_,hc,hl⟩
    refine ⟨Z.map brickAnchor,nodup_map_of_injective _ ?_ _ hn,by simpa using hl,?_⟩
    · intro p q he
      simpa only [brick_index_anchor] using congrArg brickIndex he
    · intro e
      rw [hc]
      constructor
      · rintro ⟨p,hp,h⟩
        exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,(integer_box_at_brick p e).mpr h⟩
      · rintro ⟨a,ha,h⟩
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
        exact ⟨p,hp,(integer_box_at_brick p e).mp h⟩

namespace GridDrawing
variable {α : Type}
def outputEdges (D : GridDrawing α) : List Edge :=
  D.candidates.flatMap fun p => [e0 p,e1 p,e2 p,e3 p,e4 p,e5 p,e6 p,e7 p]

theorem output_edges_spec (D : GridDrawing α) (e : Edge) :
    e∈D.outputEdges ↔ inGS D.boxes e := by
  have ha (p) : D.boxes p ↔ p∈D.candidates :=
    ((full_generated_candidate_eq _ _ _ p).symm : D.boxes p ↔ Cset D.boxes p).trans (D.candidates_spec p)
  simp only [outputEdges,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,inGS,boxEdge_disj,ha]

theorem integer_square_reduction (D : GridDrawing α) (k : Nat) :
    IntegerSquareCover (fun e => e∈D.outputEdges) (D.forced.length+((D.edges.map D.offset).sum+min k D.n)) ↔
      HasOriginalVC (D.edges.map (fun e => (D.u e,D.v e))) k := by
  have he : (fun e => e∈D.outputEdges)=inGS D.boxes := funext (fun e => propext (D.output_edges_spec e))
  rw [he,integer_square_cover_iff,D.exact_cover_arbitrary_budget]
end GridDrawing

/-- A lattice point on the perimeter, including the four side midpoints. -/
def perimeterPoint (a z : Point) : Prop :=
  a.1 ≤ z.1 ∧ z.1 ≤ a.1+2 ∧ a.2 ≤ z.2 ∧ z.2 ≤ a.2+2 ∧
    (z.1=a.1 ∨ z.1=a.1+2 ∨ z.2=a.2 ∨ z.2=a.2+2)

def unitEnds : Edge → Point × Point
  | .h x y => ((x,y),(x+1,y))
  | .v x y => ((x,y),(x,y+1))

/-- The eight perimeter vertices induce precisely the perimeter edges. -/
theorem perimeter_induces_square (a : Point) (e : Edge) :
    integerBoxEdge a e ↔ perimeterPoint a (unitEnds e).1 ∧ perimeterPoint a (unitEnds e).2 := by
  cases e <;> simp only [integerBoxEdge,unitEnds,perimeterPoint] <;> omega

def drawnVertex (S : Point → Prop) (z : Point) : Prop :=
  ∃ p, S p ∧ perimeterPoint (brickAnchor p) z

def InducedGridEdges (V : Point → Prop) (G : Edge → Prop) : Prop :=
  ∀ e, G e ↔ V (unitEnds e).1 ∧ V (unitEnds e).2

/-- Each staggered configuration of two endpoints must have one of its two edge owners. -/
def seamFilled (S : Point → Prop) : Prop := ∀ i j : Int,
  (S (i,j) → S (i+2,j-1) → S (i+1,j) ∨ S (i+1,j-1)) ∧
  (S (i,j) → S (i+1,j+1) → S (i+1,j) ∨ S (i,j+1))

private theorem horizontal_gap_positions (p q : Point) (x y : Int)
    (hp : perimeterPoint (brickAnchor p) (x,y))
    (hq : perimeterPoint (brickAnchor q) (x+1,y))
    (hnp : ¬ integerBoxEdge (brickAnchor p) (.h x y))
    (hnq : ¬ integerBoxEdge (brickAnchor q) (.h x y)) :
    x=2*p.1+p.2+2 ∧ ((q=(p.1+2,p.2-1) ∧ y=2*p.2) ∨
      (q=(p.1+1,p.2+1) ∧ y=2*p.2+2)) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [perimeterPoint,brickAnchor,integerBoxEdge,Prod.mk.injEq] at *
  omega

private theorem between_perimeters_vertical (p q : Point) (x y : Int)
    (hp : perimeterPoint (brickAnchor p) (x,y))
    (hq : perimeterPoint (brickAnchor q) (x,y+1)) :
    integerBoxEdge (brickAnchor p) (.v x y) ∨ integerBoxEdge (brickAnchor q) (.v x y) := by
  simp only [perimeterPoint,brickAnchor,integerBoxEdge] at *
  omega

theorem induced_grid_of_seams (S : Point → Prop) (hs : seamFilled S) :
    InducedGridEdges (drawnVertex S) (inGS S) := by
  intro e
  constructor
  · rintro ⟨p,hp,he⟩
    have h := (perimeter_induces_square _ _).mp ((integer_box_at_brick _ _).mpr he)
    exact ⟨⟨p,hp,h.1⟩,⟨p,hp,h.2⟩⟩
  · rintro ⟨⟨p,hsp,hp⟩,⟨q,hsq,hq⟩⟩
    have add (r : Point) (h : S r) (hb : integerBoxEdge (brickAnchor r) e) :
        inGS S e := ⟨r,h,(integer_box_at_brick _ _).mp hb⟩
    cases e with
    | v x y =>
      rcases between_perimeters_vertical _ _ _ _ hp hq with h|h
      · exact add p hsp h
      · exact add q hsq h
    | h x y =>
      by_cases h : integerBoxEdge (brickAnchor p) (.h x y)
      · exact add p hsp h
      by_cases h' : integerBoxEdge (brickAnchor q) (.h x y)
      · exact add q hsq h'
      obtain ⟨hx,hgap⟩ := horizontal_gap_positions p q x y hp hq h h'
      rcases hgap with ⟨rfl,hy⟩|⟨rfl,hy⟩
      · rcases (hs p.1 p.2).1 hsp hsq with hr|hr
        all_goals apply add _ hr; simp only [integerBoxEdge,brickAnchor]; omega
      · rcases (hs p.1 p.2).2 hsp hsq with hr|hr
        all_goals apply add _ hr; simp only [integerBoxEdge,brickAnchor]; omega
/-- Every two members at triangular-grid distance at most four share a member within two of both. -/
def HasLocalMidpoints (A : Region) : Prop := ∀ p q : Point,
  A p.1 p.2 → A q.1 q.2 → within p q 4 →
    ∃ m : Point, A m.1 m.2 ∧ within p m 2 ∧ within q m 2

private theorem close_iff_near (A : Region) (p : Point) :
    close A p.1 p.2 ↔ ∃ t : Point, A t.1 t.2 ∧ within p t 1 := by
  constructor
  · intro h
    obtain ⟨t,ht,hd⟩ := close_has_witness A p h
    exact ⟨t,ht,(within_iff_dT _ _ _).mpr hd⟩
  · rintro ⟨t,ht,hd⟩
    exact close_of_mem_dT A p t ht ((within_iff_dT _ _ _).mp hd)

private theorem fill_between (A : Region) (hm : HasLocalMidpoints A)
    (u v f g : Point) (hu : close A u.1 u.2) (hv : close A v.1 v.2)
    (near : ∀ a b, within u a 1 → within v b 1 → within a b 4)
    (cross : ∀ a b m, within u a 1 → within v b 1 →
      ¬within f a 1 → ¬within g a 1 → ¬within f b 1 → ¬within g b 1 →
      within a m 2 → within b m 2 → within f m 1 ∨ within g m 1) :
    close A f.1 f.2 ∨ close A g.1 g.2 := by
  classical
  by_cases hf : close A f.1 f.2
  · exact Or.inl hf
  by_cases hg : close A g.1 g.2
  · exact Or.inr hg
  have miss (p t : Point) (h : ¬close A p.1 p.2) (ht : A t.1 t.2) : ¬within p t 1 :=
    fun hw => h ((close_iff_near A p).mpr ⟨t,ht,hw⟩)
  obtain ⟨a,ha,hu⟩ := (close_iff_near _ _).mp hu
  obtain ⟨b,hb,hv⟩ := (close_iff_near _ _).mp hv
  obtain ⟨m,hm',ham,hbm⟩ := hm a b ha hb (near a b hu hv)
  exact (cross a b m hu hv (miss _ _ hf ha) (miss _ _ hg ha)
    (miss _ _ hf hb) (miss _ _ hg hb) ham hbm).elim
    (fun h => Or.inl ((close_iff_near _ _).mpr ⟨m,hm',h⟩))
    (fun h => Or.inr ((close_iff_near _ _).mpr ⟨m,hm',h⟩))

theorem seams_of_local_midpoints (A : Region) (hm : HasLocalMidpoints A) :
    seamFilled (fun p => close A p.1 p.2) := by
  intro i j
  constructor
  · intro hu hv
    apply fill_between A hm (i,j) (i+2,j-1) (i+1,j) (i+1,j-1) hu hv
    all_goals simp only [within]; intros; omega
  · intro hu hv
    apply fill_between A hm (i,j) (i+1,j+1) (i+1,j) (i,j+1) hu hv
    all_goals simp only [within]; intros; omega

private theorem canonical_short_distance (b : Bool) (s t : Nat)
    (hs : s≤routeSteps b) (ht : t≤routeSteps b) (r : Nat) (hr : r≤4) :
    within (canonicalRoutePoint b s) (canonicalRoutePoint b t) r ↔ s≤t+r ∧ t≤s+r := by
  cases b with
  | false => simp only [canonicalRoutePoint,within,Bool.false_eq_true,ite_false]; omega
  | true =>
    change s≤45 at hs
    change t≤45 at ht
    change within (roofParam s) (roofParam t) r ↔ _
    rcases roof_param_spec s (by omega) (by omega) with ⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩ <;>
      rcases roof_param_spec t (by omega) (by omega) with ⟨_,_,h'⟩|⟨_,_,h'⟩|⟨_,_,h'⟩|⟨_,_,h'⟩|⟨_,_,h'⟩ <;>
      simp only [h,h',within] <;> omega

private theorem route_short_distance (e : RoutedHost) (s t : Nat)
    (hs : s≤routeSteps e.detour) (ht : t≤routeSteps e.detour) (r : Nat) (hr : r≤4) :
    within (routeVertex e s) (routeVertex e t) r ↔ s≤t+r ∧ t≤s+r :=
  (within_shift _ _ _ r).trans ((within_orient _ _ _ r e.host.direction.isLt).trans
    (canonical_short_distance e.detour s t hs ht r hr))

theorem host_route_midpoints (e : RoutedHost) : HasLocalMidpoints (fun x y => hostRoute e (x,y)) := by
  intro p q hp hq hw
  obtain ⟨s,hs,rfl⟩ := (host_route_iff_vertex e p).mp hp
  obtain ⟨t,ht,rfl⟩ := (host_route_iff_vertex e q).mp hq
  have hst := (route_short_distance e s t hs ht 4 (by decide)).mp hw
  let k := (s+t)/2
  have hk : k≤routeSteps e.detour := by dsimp [k]; omega
  refine ⟨routeVertex e k,(host_route_iff_vertex e _).mpr ⟨k,hk,rfl⟩,
    (route_short_distance e s k hs hk 2 (by decide)).mpr ?_,
    (route_short_distance e t k ht hk 2 (by decide)).mpr ?_⟩ <;> dsimp [k] <;> omega

private inductive JunctionRay where | east | northwest | south

private def JunctionRay.atLength : JunctionRay → Int → Point
  | .east, t => (t,0)
  | .northwest, t => (-t,t)
  | .south, t => (0,-t)

private def JunctionRay.limit (a b c : Int) : JunctionRay → Int
  | .east => a
  | .northwest => b
  | .south => c

private theorem junction_ray_spec (a b c : Int) (p : Point) :
    finiteJunction a b c p.1 p.2 ↔
      ∃ (i : JunctionRay) (t : Int), 0≤t ∧ t≤i.limit a b c ∧ p=i.atLength t := by
  constructor
  · rintro ((h|h)|h)
    · exact ⟨.east,p.1,h.1.1,h.2,Prod.ext rfl h.1.2⟩
    · refine ⟨.northwest,p.2,?_,h.2,Prod.ext ?_ rfl⟩ <;> obtain ⟨⟨_,_⟩,_⟩ := h <;> (try dsimp [JunctionRay.atLength]) <;> omega
    · refine ⟨.south,-p.2,?_,h.2,Prod.ext h.1.1 ?_⟩ <;> obtain ⟨⟨_,_⟩,_⟩ := h <;> (try dsimp [JunctionRay.atLength]) <;> omega
  · rintro ⟨i,t,ht,hl,rfl⟩
    cases i <;> simp [finiteJunction,finiteRay0,finiteRay2,finiteRay4,ray0,ray2,ray4,
      JunctionRay.atLength,JunctionRay.limit] at * <;> omega

private theorem small_junction_midpoint (a b c : Int) (p q : Point)
    (hp : finiteJunction a b c p.1 p.2) (hq : finiteJunction a b c q.1 q.2)
    (wp : within (0,0) p 4) (wq : within (0,0) q 4) (hw : within p q 4) :
    ∃ m : Point, finiteJunction a b c m.1 m.2 ∧ within (0,0) m 2 ∧ within p m 2 ∧ within q m 2 := by
  obtain ⟨i,s,hs,hl,rfl⟩ := (junction_ray_spec _ _ _ _).mp hp
  obtain ⟨j,t,ht,hk,rfl⟩ := (junction_ray_spec _ _ _ _).mp hq
  by_cases h : t≤s
  · let u := max 0 (s-2)
    refine ⟨i.atLength u,(junction_ray_spec _ _ _ _).mpr ⟨i,u,by dsimp [u]; omega,by dsimp [u]; omega,rfl⟩,?_⟩
    cases i <;> cases j <;> simp only [JunctionRay.atLength,within,u] at wp wq hw ⊢ <;> omega
  · let u := max 0 (t-2)
    refine ⟨j.atLength u,(junction_ray_spec _ _ _ _).mpr ⟨j,u,by dsimp [u]; omega,by dsimp [u]; omega,rfl⟩,?_⟩
    cases i <;> cases j <;> simp only [JunctionRay.atLength,within,u] at wp wq hw ⊢ <;> omega

private theorem near_node_midpoint (E : List RoutedHost) (hU : UniqueRouting E)
    (v p q : Point) (hp : routedStarRegion E v p.1 p.2) (hq : routedStarRegion E v q.1 q.2)
    (wp : within (0,0) (nodeLocal v p) 4) (wq : within (0,0) (nodeLocal v q) 4)
    (hw : within p q 4) : ∃ m : Point, routedRegion E m.1 m.2 ∧ within p m 2 ∧ within q m 2 := by
  rw [routed_star_eq_frame E hU v] at hp hq
  let ks := nodeKinds E v
  have small (s : Point) (h : within (0,0) s 4) : dT (0,0) s ≤ 8 := by
    have := (within_iff_dT _ _ _).mp h
    omega
  obtain ⟨z,hz,wo,wpz,wqz⟩ := small_junction_midpoint _ _ _ _ _
    ((mixed_tripod_near_origin ks _ (small _ wp)).mp hp)
    ((mixed_tripod_near_origin ks _ (small _ wq)).mp hq)
    wp wq ((within_node_local v p q 4).mpr hw)
  have hex : ∃ m, nodeLocal v m=z := by
    by_cases hc : color v=1
    · exact ⟨(z.1+40*v.1,z.2+40*v.2),by apply Prod.ext <;> simp [nodeLocal,hc]⟩
    · exact ⟨(40*v.1-z.2,40*v.2+z.1+z.2),by apply Prod.ext <;> simp [nodeLocal,hc] <;> omega⟩
  obtain ⟨m,hm⟩ := hex
  have hzm : dT (0,0) z ≤ 8 := Nat.le_trans ((within_iff_dT _ _ _).mp wo) (by decide)
  have hstar : routedStarRegion E v m.1 m.2 := by
    rw [routed_star_eq_frame E hU v]
    change mixedTripod ks (nodeLocal v m).1 (nodeLocal v m).2
    rw [hm]
    exact (mixed_tripod_near_origin ks _ hzm).mpr hz
  obtain ⟨g,hg,_,hr⟩ := hstar
  rw [←hm] at wpz wqz
  exact ⟨m,⟨g,hg,hr⟩,(within_node_local _ _ _ _).mp wpz,(within_node_local _ _ _ _).mp wqz⟩

theorem routed_region_midpoints (E : List RoutedHost) (hU : UniqueRouting E) :
    HasLocalMidpoints (routedRegion E) := by
  classical
  intro p q hp hq hw
  obtain ⟨e,he,hp⟩ := hp
  obtain ⟨f,hf,hq⟩ := hq
  by_cases hk : hostKey e.host=hostKey f.host
  · have hc := hU e he f hf (congrArg Prod.fst hk) (congrArg Prod.snd hk)
    obtain ⟨m,hm,hm1,hm2⟩ := host_route_midpoints f p q
      ((same_key_choice_route_iff e f p hk hc).mp hp) hq hw
    exact ⟨m,⟨f,hf,hm⟩,hm1,hm2⟩
  have hex : ∃ v, hostIncident e.host v ∧ hostIncident f.host v := by
    apply Classical.byContradiction
    intro hn
    have hs := disjoint_host_tubes_separated _ _ p q _ _ e.host.direction.isLt f.host.direction.isLt
      ((hosts_disjoint_iff_no_common e.host f.host).mpr hn)
      (route_in_host_tube e p hp) (route_in_host_tube f q hq)
    have := (within_iff_dT _ _ _).mp hw
    omega
  obtain ⟨v,hev,hfv⟩ := hex
  let i := nodeSlot v e.host.direction.val
  let j := nodeSlot v f.host.direction.val
  have hi := node_slot_lt v _ e.host.direction.isLt
  have hj := node_slot_lt v _ f.host.direction.isLt
  have hn : i≠j := by
    intro h
    have h' := same_node_slot_key e.host f.host v hev hfv h
    exact hk (Prod.ext h'.1 h'.2)
  have arm (g : RoutedHost) (x : Point) (hg : g∈E) (hv : hostIncident g.host v) (hr : hostRoute g x) :=
    (mixed_arm_congr_kind (nodeKinds E v) (fun _ => endpointKind g v) _ _ _
      (node_slot_lt v _ g.host.direction.isLt) (node_kinds_agree E hU g v hg hv)).mpr
      ((host_route_endpoint_frame g v x hv).mp hr)
  have wpq := (within_node_local v p q 4).mpr hw
  have ws : within (0,0) (nodeLocal v p) 4 ∧ within (0,0) (nodeLocal v q) 4 := by
    by_cases hij : i<j
    · exact mixed_arms_close (nodeKinds E v) i j _ _ hi hj hij (arm e p he hev hp) (arm f q hf hfv hq) wpq
    · have wqp : within (nodeLocal v q) (nodeLocal v p) 4 := by simp only [within] at wpq ⊢; omega
      exact (mixed_arms_close (nodeKinds E v) j i _ _ hj hi (by omega)
        (arm f q hf hfv hq) (arm e p he hev hp) wqp).symm
  exact near_node_midpoint E hU v p q ⟨e,he,hev,hp⟩ ⟨f,hf,hfv,hq⟩ ws.1 ws.2 hw

theorem generated_region_midpoints (V : List Point) (H : List HoneyHost) (choose : Point → Nat → Bool) :
    HasLocalMidpoints (fullGeneratedRegion V H choose) := by
  intro p q hp hq hw
  have hd := (within_iff_dT _ _ _).mp hw
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · obtain ⟨a,ha,hpa⟩ := hp
    obtain ⟨b,hb,hqb⟩ := hq
    change p=scaledAnchor a at hpa
    change q=scaledAnchor b at hqb
    have hab : a=b := by
      apply Classical.byContradiction
      intro hn
      rw [hpa,hqb] at hd
      have := scaled_vertices_separated a b hn
      omega
    have he : q=p := by rw [hqb,←hab,←hpa]
    rw [he]
    exact ⟨p,Or.inl ⟨a,ha,hpa⟩,by simp [within],by simp [within]⟩
  · have := generated_isolates_routes_separated V H choose p q hp hq
    omega
  · have hs := generated_isolates_routes_separated V H choose q p hq hp
    rw [dT_symmetric q p] at hs
    omega
  · obtain ⟨m,hm,hpm,hqm⟩ := routed_region_midpoints _ (route_host_list_unique H choose) p q hp hq hw
    exact ⟨m,Or.inr hm,hpm,hqm⟩

theorem GridDrawing.output_grid_induced {α : Type} (D : GridDrawing α) :
    InducedGridEdges (drawnVertex D.boxes) (fun e => e∈D.outputEdges) := by
  intro e
  exact (D.output_edges_spec e).trans ((induced_grid_of_seams D.boxes
    (seams_of_local_midpoints D.region (generated_region_midpoints _ _ _))) e)




/-! ## 内核审计

以下 `#print axioms` 必须只报告 `propext / Classical.choice / Quot.sound`，
不得出现 `sorryAx` 或自定义公理。`run_check.py` 会解析这些行。 -/

#print axioms close_ray0
#print axioms close_ray2
#print axioms close_ray4
#print axioms close_union
#print axioms stable_ray0
#print axioms stable_line
#print axioms stable_point
#print axioms stable_bend
#print axioms stable_junction
#print axioms anchorA_injective
#print axioms anchors_disjoint
#print axioms core_eq_template
#print axioms template_stability_summary
#print axioms budget_K_decomp
#print axioms budget_K_le_M
#print axioms inBallRay0
#print axioms inBallRay2
#print axioms inBallRay4
#print axioms natAbs_le_iff
#print axioms within_iff_dT
#print axioms two_rays_imply_origin_02
#print axioms two_rays_imply_origin_04
#print axioms two_rays_imply_origin_24
#print axioms boxEdge_e0
#print axioms boxEdge_e1
#print axioms boxEdge_e2
#print axioms boxEdge_e3
#print axioms boxEdge_e4
#print axioms boxEdge_e5
#print axioms boxEdge_e6
#print axioms boxEdge_e7
#print axioms owner_e0
#print axioms owner_e1
#print axioms owner_e2
#print axioms owner_e3
#print axioms owner_e4
#print axioms owner_e5
#print axioms owner_e6
#print axioms owner_e7
#print axioms neighbor_right
#print axioms neighbor_up
#print axioms neighbor_upleft
#print axioms neighbor_left
#print axioms neighbor_down
#print axioms neighbor_downright
#print axioms boundary_covered_iff
#print axioms legal_iff_candidate
#print axioms boxEdge_disj
#print axioms Fset_implies_S
#print axioms Cset_cases
#print axioms Cset_legal_edge
#print axioms edge_owner_other
#print axioms neighbor_ne
#print axioms neighbor_edge
#print axioms cover_iff_F_U
#print axioms length_le_of_subset
#print axioms length_eq_of_subset_antisymm
#print axioms nodup_append_of_nodup
#print axioms length_le_add_of_subset_append
#print axioms Fset_not_Uset
#print axioms cover_of_vertex_cover
#print axioms length_filter_add_compl
#print axioms vertex_cover_of_cover
#print axioms lemma1_budget_iff
#print axioms pairs_cover_le
#print axioms nodup_map_of_injective
#print axioms pairFamily_nodup
#print axioms pairFamily_length
#print axioms pairFamily_disjoint
#print axioms Yint_nodup
#print axioms Yint_mem
#print axioms pairFamily_meet
#print axioms path_internal_ge
#print axioms pairFamilyOff_length
#print axioms pairFamilyOff_nodup
#print axioms pairFamilyOff_disjoint
#print axioms pairFamilyOff_meet
#print axioms path_internal_ge_endpoints
#print axioms sum_lower
#print axioms repair_length
#print axioms repair_cover
#print axioms reverse_decode
#print axioms toCert_c
#print axioms fullCover
#print axioms mem_evens
#print axioms mem_odds
#print axioms mem_noneMid
#print axioms internalF_true
#print axioms internalF_zero
#print axioms internalF_last
#print axioms evens_nodup
#print axioms odds_nodup
#print axioms noneMid_nodup
#print axioms y_left_nodup
#print axioms y_right_nodup
#print axioms y_none_nodup
#print axioms length_evens
#print axioms length_odds
#print axioms length_noneMid
#print axioms length_y_none
#print axioms hcov_left
#print axioms hcov_right
#print axioms hcov_none
#print axioms Yint_left
#print axioms Yint_right
#print axioms Yint_none
#print axioms coverLeft_c
#print axioms coverRight_c
#print axioms coverNone_c
#print axioms coverLeft_left
#print axioms coverRight_left
#print axioms coverRight_right
#print axioms coverNone_left
#print axioms coverNone_right
#print axioms path_cost_left
#print axioms path_cost_right
#print axioms path_cost_none
#print axioms certsOf_flags
#print axioms family_reverse_decode
#print axioms family_decode_of_uncovered
#print axioms last_not_mem_left
#print axioms zero_not_mem_right
#print axioms y_both_nodup
#print axioms hcov_both
#print axioms Yint_both
#print axioms coverBoth_c
#print axioms coverBoth_left
#print axioms coverBoth_right
#print axioms ofVC_c
#print axioms ofVC_r
#print axioms ofVC_edge
#print axioms familyOfVC_costs
#print axioms familyOfVC_rs
#print axioms familyOfVC_budget
#print axioms familyOfVC_edges
#print axioms subdivision_budget_iff
#print axioms hasBoxCover_iff_uvc
#print axioms main_reduction_core
#print axioms exists_exact_size
#print axioms hasBoxCoverExact_iff_le
#print axioms main_reduction_exact
#print axioms within_add
#print axioms dT_triangle
#print axioms within_one_cases
#print axioms close_of_mem_dT
#print axioms close_has_witness
#print axioms core_of_local_templates
#print axioms aOf_color
#print axioms bOf_color
#print axioms aOf_mem_W
#print axioms bOf_mem_W
#print axioms recoverA_aOf
#print axioms recoverB_bOf
#print axioms ab_edge_dir
#print axioms horiz_edge_dir
#print axioms vert_edge_dir
#print axioms anchorB_injective
#print axioms map_aOf_nodup
#print axioms map_bOf_nodup
#print axioms map_aOf_bOf_disjoint
#print axioms subdivision_size_bound
#print axioms degree_le_three
#print axioms both_sides_degree
#print axioms one_side_A_degree
#print axioms one_side_B_degree
#print axioms isolated_degree
#print axioms extH_inj
#print axioms extV_inj
#print axioms extH_extV_ne
#print axioms int_inj
#print axioms extH_int_ne
#print axioms extV_int_ne
#print axioms extEdge_inj
#print axioms intEdge_inj
#print axioms extEdge_intEdge_disjoint
#print axioms subdivision_edges_nodup
#print axioms extEdge_noloop
#print axioms intEdge_noloop
#print axioms assemble_edge_count
#print axioms assemble_subdiv_graph
#print axioms keptVerts_nodup
#print axioms keptVerts_subset
#print axioms mem_keptVerts_a
#print axioms mem_keptVerts_b
#print axioms assemble_subdiv_graph_auto
#print axioms adj_extEdge
#print axioms adj_intEdge
#print axioms path_extEdge
#print axioms path_intEdge
#print axioms path_both
#print axioms witness_row_01
#print axioms witness_row_02
#print axioms witness_row_03
#print axioms witness_row_04
#print axioms witness_row_05
#print axioms witness_row_06
#print axioms witness_row_07
#print axioms witness_row_08
#print axioms witness_row_09
#print axioms witness_row_10
#print axioms witness_row_11
#print axioms witness_row_12
#print axioms witness_row_13
#print axioms witness_row_14
#print axioms witness_row_15
#print axioms witness_row_16
#print axioms witness_row_17
#print axioms witness_row_18
#print axioms witness_row_19

#print axioms stable_empty
#print axioms stable_of_template
#print axioms stable_translate
#print axioms stable_rotate
#print axioms core_of_stable_local_regions
#print axioms allSix_iff_neighbors
#print axioms mem_implies_six_close
#print axioms candidate_eq_close_of_stable
#print axioms residual_eq_of_stable
#print axioms stable_of_local_regions
#print axioms residual_eq_of_local_regions
#print axioms ball_diameter_bound
#print axioms separated_regions_not_both_visible
#print axioms within_shift
#print axioms within_turn
#print axioms dT_shift
#print axioms dT_turn
#print axioms roof_nonadjacent_separated
#print axioms roof_visible_indices_adjacent
#print axioms roof_no_three_visible
#print axioms close_mono_region
#print axioms allSix_close_mono
#print axioms stable_finite_segment
#print axioms stable_finite_bend
#print axioms stable_finite_junction
#print axioms stable_rotate_times
#print axioms stable_roof_pair
#print axioms roof_local_pair
#print axioms stable_roof_region
#print axioms roof_residual_eq
#print axioms roof_envelope
#print axioms roof_near_origin
#print axioms stable_roof_arm
#print axioms roof_arms_close
#print axioms roof_two_visible_near_origin
#print axioms roof_tripod_near_origin
#print axioms roof_tripod_local_regions
#print axioms stable_roof_tripod
#print axioms roof_tripod_residual_eq
#print axioms dT_symmetric
#print axioms disjoint_hosts_separated
#print axioms disjoint_host_tubes_separated
#print axioms disjoint_host_tubes_not_both_visible
#print axioms roof_projection
#print axioms within_orient
#print axioms oriented_roof_in_host_tube
#print axioms disjoint_oriented_roofs_separated
#print axioms disjoint_oriented_roofs_not_both_visible
#print axioms stable_finite_junction_any
#print axioms stable_variant
#print axioms variant_envelope
#print axioms variant_near_origin
#print axioms stable_mixed_arm
#print axioms mixed_arms_close
#print axioms mixed_two_visible_near_origin
#print axioms mixed_tripod_near_origin
#print axioms mixed_tripod_local_regions
#print axioms stable_mixed_tripod
#print axioms mixed_tripod_residual_eq
#print axioms honey_host_colors
#print axioms red_end_color
#print axioms blue_end_color
#print axioms incident_iff_colored_ends
#print axioms shared_vertex_colored
#print axioms visible_hosts_share_colored
#print axioms pairwise_coordinates_common
#print axioms visible_hosts_common_endpoint
#print axioms route_in_host_tube
#print axioms route_visible_implies_host_visible
#print axioms visible_routes_common_endpoint
#print axioms routed_region_local_star
#print axioms routed_region_local_star_eq
#print axioms host_local_placed
#print axioms host_placed_local
#print axioms host_placed_baseline
#print axioms oriented_roof_iff_local
#print axioms on_scaled_host_iff_local
#print axioms host_route_iff_local
#print axioms host_direction_colors
#print axioms host_start_ne_finish
#print axioms node_slot_lt
#print axioms host_route_endpoint_frame
#print axioms stable_node_frame
#print axioms node_slot_injective
#print axioms incident_same_direction_start
#print axioms same_node_slot_key
#print axioms route_host_list_unique
#print axioms endpoint_kind_eq_same_slot
#print axioms node_kinds_case
#print axioms node_kinds_agree
#print axioms mixed_arm_congr_kind
#print axioms mixed_arm_nonabsent
#print axioms mixed_tripod_iff_arm
#print axioms routed_star_eq_frame
#print axioms stable_routed_star
#print axioms stable_routed_region
#print axioms stable_generated_routes
#print axioms generated_routes_residual_eq
#print axioms generated_routes_candidate_eq
#print axioms scaled_vertices_separated
#print axioms isolated_vertex_host_separated
#print axioms isolated_vertex_tube_separated
#print axioms stable_point_at
#print axioms stable_isolated_region
#print axioms stable_separated_union
#print axioms mem_isolated_vertices
#print axioms generated_isolates_routes_separated
#print axioms stable_full_generated_region
#print axioms full_generated_residual_eq
#print axioms full_generated_candidate_eq
#print axioms host_route_contains_endpoint
#print axioms full_generated_contains_vertex
#print axioms full_generated_region_explicit_vertices
#print axioms within_node_local
#print axioms node_local_eq_zero
#print axioms neighbor_within_one
#print axioms mixed_arms_unit_close
#print axioms shared_routes_unit_close
#print axioms shared_routes_intersection
#print axioms hosts_disjoint_iff_no_common
#print axioms near_routes_common_endpoint
#print axioms distinct_routes_intersection
#print axioms distinct_routes_adjacency
#print axioms isolated_scaled_vertices_not_adjacent
#print axioms generated_isolate_route_not_adjacent
#print axioms same_key_choice_route_iff
#print axioms routed_neighbor_in_one_path
#print axioms full_generated_neighbor_in_one_path
#print axioms roof_param_spec
#print axioms roof_region_iff_parameter
#print axioms roof_param_injective
#print axioms roof_param_neighbor
#print axioms canonical_route_iff_parameter
#print axioms canonical_route_injective
#print axioms canonical_route_neighbor
#print axioms canonical_route_start
#print axioms canonical_route_finish
#print axioms neighbor_iff_within_ne
#print axioms host_placed_eq_iff
#print axioms neighbor_host_placed_iff
#print axioms host_route_iff_vertex
#print axioms route_vertex_injective
#print axioms route_vertex_neighbor
#print axioms route_vertex_start
#print axioms route_vertex_finish
#print axioms route_interior_not_on_other
#print axioms full_generated_edge_iff_parameter_steps
#print axioms mem_route_selected
#print axioms route_selected_nodup
#print axioms generated_cover_selects_successive
#print axioms generated_odd_internal_lower
#print axioms generated_odd_internal_extra
#print axioms detour_steps_odd
#print axioms nodup_map_on_members
#print axioms mem_route_internal_points
#print axioms route_internal_points_length
#print axioms route_internal_points_nodup
#print axioms route_internal_points_subset
#print axioms route_internal_points_disjoint
#print axioms generated_odd_actual_internal_lower
#print axioms generated_odd_actual_internal_extra
#print axioms disjoint_family_flatMap_nodup
#print axioms disjoint_family_total_le
#print axioms sum_map_le_on_members
#print axioms odd_route_internal_family_disjoint
#print axioms odd_route_internal_family_total_le
#print axioms generated_odd_route_cost_le
#print axioms generated_odd_family_cost_le
#print axioms neighbor_symmetry
#print axioms reverse_simple_start
#print axioms reverse_simple_finish
#print axioms reverse_simple_twice
#print axioms joined_vertex_left
#print axioms joined_vertex_right
#print axioms joined_vertex_injective
#print axioms joined_vertex_successive
#print axioms join_simple_steps
#print axioms join_simple_start
#print axioms join_simple_finish
#print axioms join_simple_vertex_count
#print axioms simple_path_vertices_length
#print axioms simple_path_vertices_nodup
#print axioms joined_vertices_count
#print axioms analytic_finite_junction_stable
#print axioms analytic_finite_junction_witness
#print axioms mem_simple_selected
#print axioms simple_selected_nodup
#print axioms simple_selected_cover
#print axioms simple_internal_length
#print axioms simple_internal_nodup
#print axioms simple_internal_subset
#print axioms whole_odd_path_lower
#print axioms whole_odd_path_extra
#print axioms whole_instance_cost
#print axioms mem_selected_original
#print axioms selected_original_nodup
#print axioms mem_simple_internal
#print axioms whole_family_budget_le
#print axioms whole_family_baseline_bound
#print axioms decode_from_realized_whole_paths
#print axioms forward_mid_length
#print axioms forward_mid_bounds
#print axioms forward_step_indices
#print axioms forward_whole_length
#print axioms forward_whole_step
#print axioms forward_whole_region_cover
#print axioms forward_whole_region_members
#print axioms exists_nodup_same_points
#print axioms normalize_region_cover
#print axioms encode_to_realized_whole_paths
#print axioms simple_path_edge_neighbor
#print axioms simple_path_edge_reverse_forward
#print axioms simple_path_edge_reverse_iff
#print axioms simple_path_edge_join_left
#print axioms simple_path_edge_join_right
#print axioms simple_path_edge_join_iff
#print axioms generated_edges_transfer_to_whole_paths
#print axioms assembled_host_edge_transport
#print axioms assembled_generated_edge_exhaustive
#print axioms assembled_vertex_on_host
#print axioms assembled_intersection_endpoint
#print axioms assembled_join_intersection
#print axioms assemble_join_from_host_endpoints
#print axioms assembled_paths_disjoint
#print axioms assembled_internal_point_separated
#print axioms directed_host_incident
#print axioms directed_host_distinct
#print axioms directed_host_path_start
#print axioms directed_host_path_finish
#print axioms directed_host_assembly
#print axioms directed_host_steps
#print axioms same_host_key_incident
#print axioms simple_host_chain_vertices_nodup
#print axioms simple_host_chain_last_mem
#print axioms simple_host_chain_incident_mem
#print axioms simple_host_chain_extend_separation
#print axioms simple_host_chain_realization
#print axioms chain_family_internal_separation
#print axioms disjoint_chain_keys
#print axioms disjoint_chains_realize_disjoint
#print axioms minority_port_unique
#print axioms minority_edge_owner_unique
#print axioms host_slot_injective
#print axioms distinct_grid_points_slots_disjoint
#print axioms tagged_path_replacement_nodup
#print axioms expanded_tags_nodup
#print axioms expanded_host_path_nodup
#print axioms visit_sides_nodup
#print axioms port_expanded_path_nodup
#print axioms internal_host_end
#print axioms east_host_end
#print axioms north_host_end
#print axioms internal_grid_host_finish
#print axioms east_grid_host_finish
#print axioms north_grid_host_finish
#print axioms grid_directed_first
#print axioms grid_directed_last
#print axioms grid_directed_geometric_endpoints
#print axioms internal_connector_walk
#print axioms host_walk_append
#print axioms grid_step_host_walk
#print axioms generated_host_walk_correct
#print axioms generated_empty_walk
#print axioms generated_tag_origin
#print axioms generated_tags_nodup
#print axioms generated_host_vertices_nodup
#print axioms connector_vertex_identity
#print axioms generated_walk_vertex_identity
#print axioms generated_walk_actual_vertices_nodup
#print axioms host_walk_vertex_forms
#print axioms extend_simple_chain_by_walk
#print axioms nonempty_host_walk_to_chain
#print axioms generated_host_walk_nonempty
#print axioms generated_simple_host_chain
#print axioms generated_geometric_simple_path
#print axioms route_total_steps
#print axioms one_detour_odd_length
#print axioms simple_chain_one_detour_realization
#print axioms set_host_detour_first
#print axioms set_host_detour_last
#print axioms straight_host_walk
#print axioms one_detour_host_walk
#print axioms one_detour_walk_firsts
#print axioms straight_walk_detour_count
#print axioms one_detour_walk_count
#print axioms one_detour_walk_realization
#print axioms chain_keys_apart_of_single_intersection
#print axioms simple_chain_unique_routing
#print axioms marked_route_reconstruction
#print axioms family_marked_region_routes
#print axioms slot_intersection_at_most_one
#print axioms GridEdgeInput.marked_chain
#print axioms generated_family_global_choice
#print axioms marked_family_edge_exhaustiveness
#print axioms opposite_port_side
#print axioms grid_end_mem
#print axioms local_tag_sides
#print axioms initial_endpoint_tags
#print axioms final_endpoint_tags_aux
#print axioms distinct_ports_cannot_both_cross
#print axioms final_endpoint_tags
#print axioms endpoint_tag_allowed
#print axioms endpoint_cannot_share_two_slots
#print axioms global_choice_from_grid_ports
#print axioms routed_anchor_incident
#print axioms generated_anchor_grid_origin
#print axioms generated_original_vertex_exclusion
#print axioms generated_pair_internal_separation
#print axioms GridDrawing.residual_equivalence
#print axioms GridDrawing.exact_cover_equivalence
#print axioms GridDrawing.candidate_capacity
#print axioms GridDrawing.exact_cover_normalized
#print axioms unique_points_spec
#print axioms halo_symmetric
#print axioms GridDrawing.mem_region_list
#print axioms GridDrawing.candidates_spec
#print axioms GridDrawing.forced_spec
#print axioms GridDrawing.exact_cover_of_drawing
#print axioms GridDrawing.exact_cover_arbitrary_budget
#print axioms brick_index_anchor
#print axioms integer_box_at_brick
#print axioms legal_integer_anchor
#print axioms integer_square_cover_iff
#print axioms GridDrawing.output_edges_spec
#print axioms GridDrawing.integer_square_reduction
#print axioms perimeter_induces_square
#print axioms induced_grid_of_seams
#print axioms seams_of_local_midpoints
#print axioms host_route_midpoints
#print axioms routed_region_midpoints
#print axioms generated_region_midpoints
#print axioms GridDrawing.output_grid_induced
end SquareCover


