# 吴明宣双偏移临界反转猜想

[阅读论文（PDF）](paper.pdf) · [在线阅读正文](paper.md) · [实验数据](results.csv) · [复现代码](reproduce.py)

本研究札记比较筛后最近候选与偏移 2q 的候选在同一起点上的命中次数。临界尺度 ln X ≈ 2q² 是开放猜想；固定 q 的极限比值依赖 Hardy–Littlewood 素数元组假设。

## 复现实验

需要 Python 3.8 或更高版本及 NumPy。进入本目录后运行以下命令，输出的计数应与 results.csv 一致。程序分块处理，不需要一次保存整个区间。

```sh
python -m pip install numpy
python reproduce.py
```
