# 网格图的正方形边界覆盖：精确计数与保解压缩

**吴明宣（Mingxuan Wu）** · 研究预印本

[英文论文](paper-en.pdf) / [中文译稿](paper-zh.pdf) / [LaTeX 源稿](main.tex) / [Lean 与 Python 复现包](reproducibility.zip)

续篇研究用正方形边界的并集覆盖网格图边集，允许边界重叠。它给出固定边长判定问题的复杂性分类、精确计数方法，以及逐一对应保留覆盖方案的压缩。对于统一边长与预算 K，压缩后至多保留 16K² 条单位边。

[原论文（吴明宣、潘怡君，Hexagon 2611.01421v1）](https://hexagonmath.org/2611.01421v1) 研究边长为 2 的判定问题，作者及原稿保持不变。

## 核验与复现

复现包解压后：

```sh
(cd lean && bash check.sh)
python3 repro/reproduce_legacy.py
python3 repro/residue_count.py
python3 repro/audit_compression.py
```

Lean 使用 4.19.0，Python 只用标准库。Lean 核验的是正文所列的几何转移和关键引理，不是整篇论文的形式化。有限计算用于交叉核对，不代替一般证明。OpenAI ChatGPT 参与数学研究、起草及验证材料准备；见论文中的 AI 参与说明。
