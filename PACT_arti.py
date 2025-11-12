from phe import paillier
from phe.util import getprimeover, invert, isqrt, mulmod, powmod
import random
import time
import json
import pandas as pd
import numpy as np
from collections import Counter
from multiprocessing import Pool
import itertools
from sklearn.metrics import precision_score
from itertools import islice
import sys
import math

# Preprocessing
import sklearn
from sklearn.preprocessing import (
    LabelEncoder,
    StandardScaler,
    MinMaxScaler,
    RobustScaler,
)
from sklearn.model_selection import (
    train_test_split,
    GridSearchCV,
    StratifiedKFold,
    learning_curve,
    ShuffleSplit,
)
from sklearn.model_selection import cross_val_predict as cvp
from sklearn import metrics
from sklearn.metrics import (
    mean_absolute_error,
    mean_squared_error,
    accuracy_score,
    confusion_matrix,
    explained_variance_score,
)


def str_features_to_numeric(data):
    # Transforms all string features of the df to numeric features

    # Determination categorical features
    categorical_columns = []
    numerics = ["int8", "int16", "int32", "int64", "float16", "float32", "float64"]
    features = data.columns.values.tolist()
    for col in features:
        if data[col].dtype in numerics:
            continue
        categorical_columns.append(col)

    # Encoding categorical features
    for col in categorical_columns:
        if col in data.columns:
            le = LabelEncoder()
            le.fit(list(data[col].astype(str).values))
            data[col] = le.transform(list(data[col].astype(str).values))

    return data


def ori_to_com(num, length):
    if num < 0:
        return 2 * (1 << (length - 1)) + num
    return num


def com_to_ori(num, length):
    num = num & (1 << length) - 1
    if num > (1 << (length - 1)):
        return num - 2 * (1 << (length - 1))
    return num


def SPC_multi(pack):
    cipherComparisons = pack[0]
    pk = pack[2]
    sk = pack[3]
    records = pack[1]
    cipherSigns = []

    commSize = 0

    for i in range(len(cipherComparisons)):
        for j in range(len(cipherComparisons[0])):
            tmp = []
            for p in range(pNum):
                ret = SPC(cipherComparisons[i][j][p], records[j], pk, sk, p)
                tmp.append(ret[0])
                commSize += ret[1]
            cipherSigns.append(tmp)

    print(commSize * tNum / 1024)

    return cipherSigns


def SPC(cipherComparison, record, pk, sk, p):
    r1 = random.randint(2 ** (lr - 2), 2 ** (lr - 1))

    r2 = [
        random.randint(
            -((1 << (lm - 1))),
            (1 << (lm - 1)) - 1,
        )
        for i in range(sNum)
    ]

    br = [
        random.randint(
            0,
            1,
        )
        for i in range(sNum)
    ]

    # print(bin(sk.raw_decrypt(cipherComparison)))

    packR2BR = 0
    for s in range(sNum):
        packR2BR += (ori_to_com(r2[s], lc) + br[s] * (1 << (lc - 1))) << s * ls

    perturbCipherComparison = powmod(cipherComparison, r1, pk.nsquare)
    cipherR2BR = pk.raw_encrypt(packR2BR)
    perturbCipherComparison = mulmod(perturbCipherComparison, cipherR2BR, pk.nsquare)

    commSize = 256

    perturbComparison = sk.raw_decrypt(perturbCipherComparison)

    # print(bin(perturbComparison))

    perturbUnpackComparison = []

    for s in range(sNum):
        perturbUnpackComparison.append(com_to_ori(perturbComparison, lc))
        perturbComparison = perturbComparison >> ls

    perturbCipherSign = []

    for s in range(sNum):
        # print(bin(perturbUnpackComparison[s]))

        if s + p * sNum not in record.values():
            perturbCipherSign.append(0)
        elif perturbUnpackComparison[s] >= 0:
            commSize += 256
            perturbCipherSign.append(pk.raw_encrypt(1))
        else:
            perturbCipherSign.append(pk.raw_encrypt(0))
            commSize += 256

    # print(np.array(perturbCipherSign) == 0)

    cipherSign = []
    cipher1 = pk.raw_encrypt(1)
    for s in range(sNum):
        if s + p * sNum not in record.values():
            cipherSign.append((0, 0))

        elif br[s] == 1:
            cipherSign.append(
                (
                    mulmod(
                        powmod(perturbCipherSign[s], -1, pk.nsquare),
                        cipher1,
                        pk.nsquare,
                    ),
                    perturbCipherSign[s],
                )
            )
        else:
            cipherSign.append(
                (
                    perturbCipherSign[s],
                    mulmod(
                        powmod(perturbCipherSign[s], -1, pk.nsquare),
                        cipher1,
                        pk.nsquare,
                    ),
                )
            )

        # print(sk.raw_decrypt(cipherSign[s]))

    return cipherSign, commSize


def OTAgg(nodeSigns, paths_all, leafIdxs, nodeNums, weights, pk, sk):
    perturbedLefts = [[0 for i in range(nodeNums[j])] for j in range(nNum)]
    perturbedRights = [[0 for i in range(nodeNums[j])] for j in range(nNum)]

    ru = [random.randint(-(2 ** (lu - 1)), 2 ** (lu - 1)) for n in range(nNum)]

    ru[-1] = -sum(ru[:-1])

    # print(ru)

    cipher1 = pk.raw_encrypt(1)

    for n in range(nNum):
        for s in range(nodeNums[n]):
            if s not in leafIdxs[n]:
                ruu = random.randint(-1 << luu - 3, 1 << luu - 3)
                perturbedLefts[n][s] = powmod(
                    nodeSigns[n][s][0], ori_to_com(ruu, luu), pk.nsquare
                )
                ruu = random.randint(-1 << luu - 3, 1 << luu - 3)

                perturbedRights[n][s] = powmod(
                    nodeSigns[n][s][1], ori_to_com(ruu, luu), pk.nsquare
                )

    cipherWeights = []

    # for n in range(nNum):
    #     for s in range(nodeNums[n]):
    #         if s not in leafIdxs[n]:
    #             print(str(s) + ":")
    #             print(sk.raw_decrypt(perturbedLefts[n][s]))

    # for n in range(nNum):
    #     for s in range(nodeNums[n]):
    #         if s not in leafIdxs[n]:
    #             print(str(s) + ":")
    #             print(sk.raw_decrypt(perturbedRights[n][s]))

    allLeafNums = 0

    # print(weights)

    for n in range(nNum):
        for l in leafIdxs[n]:
            weight = pk.raw_encrypt(
                ori_to_com(int(weights[n][l] * weights_coff + ru[n]), luu)
            )

            for key, value in paths_all[n][l].items():
                if value == 0:
                    weight = mulmod(weight, perturbedLefts[n][int(key)], pk.nsquare)
                else:
                    weight = mulmod(weight, perturbedRights[n][int(key)], pk.nsquare)
            cipherWeights.append(weight)
            allLeafNums += 1

    perturbedWeights = []

    for s in range(allLeafNums):
        perturbedWeights.append(com_to_ori(sk.raw_decrypt(cipherWeights[s]), luu))

    sortedWeights = sorted(perturbedWeights, key=abs)

    # print(perturbedWeights)

    # print(sortedWeights)

    # for n in range(nNum):
    #     print(perturbedWeights.index(sortedWeights[n]))

    y = sum(sortedWeights[:nNum])
    return y / weights_coff, allLeafNums * 256


def parse_trees(trees):
    leafIdxs = [[] for n in range(nNum)]
    nodeNums = []
    splitConditions = []

    splitIdxs = {}
    for n in range(nNum):
        nodeNums.append(int(trees[n]["tree_param"]["num_nodes"]))
        nnum = 0
        lnum = 0
        loss_changes = trees[n]["loss_changes"]
        split_indices = trees[n]["split_indices"]
        splitConditions.append(trees[n]["split_conditions"])
        for i in range(len(loss_changes)):
            if loss_changes[i] != 0:
                splitIdxs[1000 * n + i] = split_indices[i]
            else:
                leafIdxs[n].append(i)

    paths_all = []
    weights = []
    for n in range(nNum):
        parents = trees[n]["parents"]
        right_children = trees[n]["right_children"]
        paths = [0 for i in range(nodeNums[n])]
        for l in leafIdxs[n]:
            path = {}
            current_node = l
            while current_node != 0:
                if current_node in right_children:
                    path[str(parents[current_node])] = 1
                else:
                    path[str(parents[current_node])] = 0
                current_node = parents[current_node]

            paths[l] = path
        weights.append(trees[n]["base_weights"])
        paths_all.append(paths)

    return paths_all, leafIdxs, nodeNums, splitIdxs, splitConditions, weights


def get_augment(train_data):
    augment_coff = []

    for s in range(dNum):
        duration = np.max(train_data[:, s]) - np.min(train_data[:, s])
        augment_coff.append((1 << (lm - 2)) / duration)
    return augment_coff


def packThres(splitIdxs, augment_coff, splitConditions):
    packThresholds = []
    records = []

    while splitIdxs != {}:
        packThreshold = [0 for i in range(pNum)]

        record = {}
        for key, value in splitIdxs.items():
            if value not in record.values():
                t = splitConditions[key // 1000][key % 1000]
                p = math.floor(value / sNum)
                packThreshold[p] += ori_to_com(-int(t * augment_coff[value]), lc) << (
                    (value - p * sNum) * ls
                )
                record[key] = int(value)
        for key in record:
            del splitIdxs[key]

        records.append(record)
        packThresholds.append(packThreshold)
    return packThresholds, records


def encrypt_multi(pack):
    data = pack[0]
    pk = pack[1]
    cipherData = []
    commSize = 0
    for i in range(len(data)):
        cipherData.append([pk.raw_encrypt(d) for d in data[i]])
        commSize += 256 * pNum

    print(commSize * tNum / 1024)

    return cipherData


def comparison_multi(pack):
    cipherData = pack[0]
    cipherThresholds = pack[1]
    pk = pack[2]
    cipherComparisons = []
    for q in range(len(cipherData)):
        tmp = []
        for ct in cipherThresholds:
            tmp.append(
                [mulmod(cipherData[q][p], ct[p], pk.nsquare) for p in range(pNum)]
            )
        cipherComparisons.append(tmp)

    return cipherComparisons


def OTAgg_multi(pack):
    nodeSigns = pack[0]
    paths_all = pack[1]
    leafIdxs = pack[2]
    nodeNums = pack[3]
    weights = pack[4]
    pk = pack[5]
    sk = pack[6]
    ys = []

    commSize = 0

    for signs in nodeSigns:
        ret = OTAgg(signs, paths_all, leafIdxs, nodeNums, weights, pk, sk)
        ys.append(ret[0])
        commSize += ret[1]

    print(commSize * tNum / 1024)

    return ys


def sigmoid(vec):
    return 1 / (1 + np.exp(-vec))


features = [
    "age",
    "job",
    "marital",
    "education",
    "default",
    "balance",
    "housing",
    "loan",
    "contact",
    "day",
    "month",
    "duration",
    "campaign",
    "pdays",
    "previous",
    "poutcome",
    "y",
]


security_parameter = 1024


lm = 15
lr = lm + 1
lc = lm + lr + 1
ls = lc + lr + 1
lu = 10
luu = 30
weights_coff = 1000
nNum = 4
sNum = 20
dNum = 40
qNum = 1000
tNum = 8
pNum = math.ceil(dNum / sNum)


def chunked(iterable, size):
    it = iter(iterable)
    return iter(lambda: tuple(islice(it, size)), ())


if __name__ == "__main__":
    public_key, private_key = paillier.generate_paillier_keypair(
        n_length=security_parameter
    )

    train_data = pd.read_csv("bank_train.csv")
    test_data = pd.read_csv("bank_test.csv")
    x_train = train_data[features[:-1]]
    y_train = train_data[features[-1]]
    x_test = test_data[features[:-1]]
    y_test = test_data[features[-1]]

    x_train = np.hstack((x_train, x_train, x_train, x_train))
    x_test = np.hstack((x_test, x_test, x_test, x_test))

    augment_coff = get_augment(np.array(x_train))

    with open("node200.json", "r", encoding="utf-8") as f:
        model = json.load(f)
    trees = model["learner"]["gradient_booster"]["model"]["trees"]

    paths_all, leafIdxs, nodeNums, splitIdxs, splitConditions, weights = parse_trees(
        trees
    )

    for i in paths_all[0]:
        if i != 0:
            print(len(i))

    # packIdxs = []

    # packThresholds, records = packThres(splitIdxs, augment_coff, splitConditions)

    # start1 = time.time()
    # packData = []
    # for q in range(qNum):
    #     data = [0 for p in range(pNum)]
    #     for d in range(dNum):
    #         p = math.floor(d / sNum)
    #         data[p] += ori_to_com(int((x_test[q][d]) * augment_coff[d]) + 1, lc) << (
    #             (d - p * sNum) * ls
    #         )
    #     packData.append(data)

    # cipherData = []

    # packData = np.array_split(packData, tNum)

    # start2 = time.time()
    # with Pool(tNum) as pool:
    #     cipherData = list(
    #         pool.map(
    #             encrypt_multi,
    #             itertools.product(packData, [public_key]),
    #         )
    #     )

    # cipherData = np.array(cipherData).reshape(qNum, pNum)

    # time1 = time.time() - start1

    # print("Data Encrytpion: " + str(time1) + "s")

    # cipherThresholds = []
    # for i in range(len(packThresholds)):
    #     cipherThresholds.append(
    #         [public_key.raw_encrypt(threshold) for threshold in packThresholds[i]]
    #     )

    # cipherData = np.array_split(cipherData, tNum)

    # start2 = time.time()
    # with Pool(tNum) as pool:
    #     cipherComparisons = list(
    #         pool.map(
    #             comparison_multi,
    #             itertools.product(cipherData, [cipherThresholds], [public_key]),
    #         )
    #     )

    # cipherComparisons = np.array(cipherComparisons).reshape(qNum, -1, pNum)

    # cipherComparisons = np.array_split(cipherComparisons, tNum)

    # with Pool(tNum) as pool:
    #     cipherSigns = list(
    #         pool.map(
    #             SPC_multi,
    #             itertools.product(
    #                 cipherComparisons,
    #                 [records],
    #                 [public_key],
    #                 [private_key],
    #             ),
    #         )
    #     )

    # # print(np.array(cipherSigns).shape)

    # time2 = time.time() - start2

    # print("Seucre Comparison: " + str(time2) + "s")

    # # print(np.array(cipherSigns).shape)

    # cipherSigns = np.array(cipherSigns).reshape(qNum, -1, pNum, sNum, 2)

    # start3 = time.time()

    # nodeSigns = [
    #     [[(0, 0) for i in range(nodeNums[j])] for j in range(nNum)] for q in range(qNum)
    # ]

    # for q in range(qNum):
    #     for i in range(len(records)):
    #         for key, value in records[i].items():
    #             p = math.floor(value / sNum)
    #             nodeSigns[q][key // 1000][key % 1000] = cipherSigns[q][i][p][
    #                 value - p * sNum
    #             ]

    # # for q in range(qNum):
    # #     print("+++++++++++++++++++++++++++++")

    # #     for n in range(nNum):
    # #         print("---------------------------")
    # #         for j in range(nodeNums[n]):
    # #             if nodeSigns[q][n][j][0] == 0:
    # #                 print("x")
    # #             else:
    # #                 print(private_key.raw_decrypt(nodeSigns[q][n][j][0]))
    # #                 print(private_key.raw_decrypt(nodeSigns[q][n][j][1]))

    # nodeSigns = list(chunked(nodeSigns, int(qNum / tNum)))

    # with Pool(tNum) as pool:
    #     ys = list(
    #         pool.map(
    #             OTAgg_multi,
    #             itertools.product(
    #                 nodeSigns,
    #                 [paths_all],
    #                 [leafIdxs],
    #                 [nodeNums],
    #                 [weights],
    #                 [public_key],
    #                 [private_key],
    #             ),
    #         )
    #     )

    # time3 = time.time() - start3

    # print("Prediction retrieve: " + str(time3) + "s")
    # ys = np.array(ys).flatten() + float(
    #     model["learner"]["learner_model_param"]["base_score"]
    # )

    # ys = 1 / (1 + np.exp(-ys))

    # y_pred = (ys >= 0.5) * 1

    # # print(ys)

    # print("Accuracy:" + str(precision_score(y_test[:qNum], y_pred, average="macro")))
